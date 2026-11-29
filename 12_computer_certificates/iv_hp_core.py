#!/usr/bin/env python3
"""
12_computer_certificates/iv_hp_core.py

Rigorous >=50-digit interval arithmetic core (mpmath.iv.dps = 65) for
computer-assisted proof certificates in the Hilbert-Polya adaptation of
Alpoge's GRH proof.

Design invariants:
  1. Active interval precision is fixed at mp.iv.dps = 65 throughout (with
     temporary boosted precision only inside exact convergent series where
     alternating cancellation is accounted for, rounded outward back to dps=65).
  2. Zero binary-float leaks: all exact rationals enter via sympy.Rational and
     exact integer division in mp.iv.
  3. Zero-trust oracle discipline: mp.mp (at 80 dps) is used strictly to suggest
     initial root brackets or candidate shifts; every theorem assertion is
     verified strictly inside mp.iv (interval Newton, Cauchy remainder bounds,
     Euler-Maclaurin remainder bounds, and complex Hermitian LDL* pivots).
  4. Workaround for mpmath 1.3.0 ctx_iv gaps: implements rigorous complex
     interval conjugation, square root, digamma/trigamma, Hurwitz-zeta jets up
     to 2nd order, and incomplete Gamma(0, a) directly on top of mp.iv
     elementary primitives.
"""

from __future__ import annotations

import math
import sys
from decimal import Decimal, ROUND_CEILING, ROUND_FLOOR, getcontext
from pathlib import Path
from typing import Any, Callable, Dict, List, Optional, Sequence, Tuple, Union

import mpmath as mp
import sympy as sp

ROOT_DIR = Path(__file__).resolve().parent.parent
SHARED_DIR = ROOT_DIR / "00_shared_spec"
if str(SHARED_DIR) not in sys.path:
    sys.path.insert(0, str(SHARED_DIR))

from conventions import CHARACTERS, CharacterSpec  # noqa: E402

IV_DPS = 65
MP_ORACLE_DPS = 80
mp.iv.dps = IV_DPS
mp.mp.dps = MP_ORACLE_DPS
getcontext().prec = 100

IvReal = Any  # mpmath.ctx_iv.ivmpf
IvComplex = Any  # mpmath.ctx_iv.ivmpc
IvVal = Union[IvReal, IvComplex]

_IVMPC_TYPE = type(mp.iv.mpc(0, 0))
_IVMPF_TYPE = type(mp.iv.mpf(0))

# Caches for exact constants and quadrature nodes/weights (keyed by active iv.dps)
_BERNOULLI_IV: Dict[Tuple[int, int], IvReal] = {}
_BERNOULLI_ABS_IV: Dict[Tuple[int, int], IvReal] = {}
_GL_CACHE: Dict[Tuple[int, int], Tuple[List[IvReal], List[IvReal]]] = {}
_GL_ERR_CONST_CACHE: Dict[Tuple[int, int], IvReal] = {}
_EPS_INV_SQRT_CACHE: Dict[str, IvComplex] = {}
_HURWITZ_LOG_CACHE: Dict[Tuple[int, int, int, int], List[IvReal]] = {}


def _ensure_bernoulli(max_m: int) -> int:
    """Populate exact rational Bernoulli B_{2m} intervals at active iv.dps; returns active dps."""
    dps = mp.iv.dps
    for m in range(1, max_m + 1):
        key = (m, dps)
        if key not in _BERNOULLI_IV:
            r = sp.bernoulli(2 * m)
            v = mp.iv.mpf(int(r.p)) / mp.iv.mpf(int(r.q))
            _BERNOULLI_IV[key] = v
            _BERNOULLI_ABS_IV[key] = abs(v)
    return dps


# =============================================================================
# 1. EXACT RATIONALS, INTERVAL PREDICATES, COMPLEX HELPERS, AND FORMATTING
# =============================================================================


def to_rational(val: Union[int, str, sp.Rational, Tuple[int, int]]) -> sp.Rational:
    """Convert an exact integer, decimal/fraction string, (p,q) tuple, or Rational."""
    if isinstance(val, sp.Rational):
        return val
    if isinstance(val, int):
        return sp.Rational(val, 1)
    if isinstance(val, tuple) and len(val) == 2:
        return sp.Rational(int(val[0]), int(val[1]))
    if isinstance(val, str):
        return sp.Rational(val)
    raise TypeError(f"Refusing non-exact input of type {type(val).__name__}: {val!r}")


def iv_rat(val: Union[int, str, sp.Rational, Tuple[int, int]]) -> IvReal:
    """Exact interval enclosure of a rational number without binary-float leaks."""
    r = to_rational(val)
    if r.q == 1:
        return mp.iv.mpf(int(r.p))
    return mp.iv.mpf(int(r.p)) / mp.iv.mpf(int(r.q))


def iv_from_endpoints(a: mp.mpf, b: mp.mpf) -> IvReal:
    """Construct an ivmpf [a, b] asserting finiteness and a <= b."""
    if not (mp.isfinite(a) and mp.isfinite(b)):
        raise ValueError(f"Non-finite interval endpoints: [{a}, {b}]")
    if a > b:
        raise ValueError(f"Inverted interval endpoints: {a} > {b}")
    return mp.iv.mpf([a, b])


def iv_point(x: mp.mpf) -> IvReal:
    """Construct a degenerate interval [x, x] from an exact mp.mpf."""
    if not mp.isfinite(x):
        raise ValueError(f"Non-finite point: {x}")
    return mp.iv.mpf([x, x])


def iv_is_finite(x: IvReal) -> bool:
    return bool(mp.isfinite(x.a) and mp.isfinite(x.b) and x.a <= x.b)


def iv_pos(x: IvReal) -> bool:
    """True iff inf(x) > 0."""
    return iv_is_finite(x) and (x.a > 0)


def iv_neg(x: IvReal) -> bool:
    """True iff sup(x) < 0."""
    return iv_is_finite(x) and (x.b < 0)


def iv_lt(x: IvReal, y: IvReal) -> bool:
    """True iff sup(x) < inf(y)."""
    return iv_is_finite(x) and iv_is_finite(y) and (x.b < y.a)


def iv_gt(x: IvReal, y: IvReal) -> bool:
    """True iff inf(x) > sup(y)."""
    return iv_is_finite(x) and iv_is_finite(y) and (x.a > y.b)


def iv_contains_zero(x: IvReal) -> bool:
    """True iff 0 in [inf(x), sup(x)]."""
    return iv_is_finite(x) and (x.a <= 0 <= x.b)


def iv_hull(x: IvReal, y: IvReal) -> IvReal:
    return iv_from_endpoints(min(x.a, y.a), max(x.b, y.b))


def iv_intersect(x: IvReal, y: IvReal) -> IvReal:
    lo = max(x.a, y.a)
    hi = min(x.b, y.b)
    if lo > hi:
        raise ValueError(f"Empty interval intersection: {x} cap {y}")
    return iv_from_endpoints(lo, hi)


def iv_to_c(z: IvVal) -> IvComplex:
    """Promote real or complex interval to ivmpc."""
    if isinstance(z, _IVMPC_TYPE):
        return z
    if isinstance(z, _IVMPF_TYPE):
        return mp.iv.mpc(z, mp.iv.mpf(0))
    if isinstance(z, (int, str, sp.Rational, tuple)):
        return mp.iv.mpc(iv_rat(z), mp.iv.mpf(0))
    raise TypeError(f"Unsupported type for iv_to_c: {type(z).__name__}")


def iv_re(z: IvVal) -> IvReal:
    return z.real if isinstance(z, _IVMPC_TYPE) else z


def iv_im(z: IvVal) -> IvReal:
    return z.imag if isinstance(z, _IVMPC_TYPE) else mp.iv.mpf(0)


def iv_conj(z: IvVal) -> IvComplex:
    """Safe complex interval conjugate (mpmath 1.3.0 iv.conj has a bug)."""
    zc = iv_to_c(z)
    return mp.iv.mpc(zc.real, -zc.imag)


def iv_c_contains_zero(z: IvVal) -> bool:
    zc = iv_to_c(z)
    return iv_contains_zero(zc.real) and iv_contains_zero(zc.imag)


def iv_c_intersect(z1: IvVal, z2: IvVal) -> IvComplex:
    a = iv_to_c(z1)
    b = iv_to_c(z2)
    return mp.iv.mpc(iv_intersect(a.real, b.real), iv_intersect(a.imag, b.imag))


def iv_abs_sq(z: IvVal) -> IvReal:
    """Non-negative interval enclosure of |z|^2 using real **2."""
    zc = iv_to_c(z)
    return (zc.real ** 2) + (zc.imag ** 2)


def iv_abs(z: IvVal) -> IvReal:
    """Rigorous enclosure of |z|."""
    if isinstance(z, _IVMPF_TYPE):
        return abs(z)
    return mp.iv.sqrt(iv_abs_sq(z))


def iv_csq(z: IvVal) -> IvComplex:
    """Complex interval square (x^2 - y^2) + 2xy i avoiding real wrapping."""
    zc = iv_to_c(z)
    return mp.iv.mpc((zc.real ** 2) - (zc.imag ** 2), 2 * zc.real * zc.imag)


def iv_cdiv_real(z: IvVal, r: IvReal) -> IvComplex:
    """Divide complex interval z by strictly non-zero real interval r."""
    zc = iv_to_c(z)
    return mp.iv.mpc(zc.real / r, zc.imag / r)


def iv_csqrt(z: IvVal) -> IvComplex:
    """
    Rigorous principal square root of complex interval z away from (-infty, 0].
    Uses Cartesian right-half-plane formula and +/- i rotation when Re(z) <= 0.
    """
    zc = iv_to_c(z)
    x, y = zc.real, zc.imag
    if iv_pos(x):
        r = mp.iv.sqrt((x ** 2) + (y ** 2))
        half = mp.iv.mpf(1) / mp.iv.mpf(2)
        u = mp.iv.sqrt((r + x) * half)
        v = y / (2 * u)
        return mp.iv.mpc(u, v)
    inv_sqrt2 = mp.iv.mpf(1) / mp.iv.sqrt(mp.iv.mpf(2))
    if iv_pos(y):
        # z = i * (-i*z), Re(-i*z) = y > 0
        w = iv_csqrt(mp.iv.mpc(y, -x))
        rot = mp.iv.mpc(inv_sqrt2, inv_sqrt2)
        return rot * w
    if iv_neg(y):
        # z = -i * (i*z), Re(i*z) = -y > 0
        w = iv_csqrt(mp.iv.mpc(-y, x))
        rot = mp.iv.mpc(inv_sqrt2, -inv_sqrt2)
        return rot * w
    raise ValueError(f"iv_csqrt interval touches branch cut (-infty, 0]: {zc}")


def iv_cosh(x: IvReal) -> IvReal:
    """Rigorous enclosure of cosh(x) = (exp(x) + exp(-x)) / 2."""
    return (mp.iv.exp(x) + mp.iv.exp(-x)) / mp.iv.mpf(2)


def iv_sinh(x: IvReal) -> IvReal:
    """Rigorous enclosure of sinh(x) = (exp(x) - exp(-x)) / 2."""
    return (mp.iv.exp(x) - mp.iv.exp(-x)) / mp.iv.mpf(2)


def format_enclosure(x: IvReal, sig_digits: int = 54) -> Dict[str, Any]:
    """
    Format a rigorous outward-rounded decimal enclosure [lo, hi] with `sig_digits`
    significant figures, formally verified to enclose x in mp.iv.
    """
    assert iv_is_finite(x), f"Cannot format non-finite interval {x}"
    with mp.workdps(MP_ORACLE_DPS):
        a_mp = mp.mpf(x.a)
        b_mp = mp.mpf(x.b)
        scale_mp = max(abs(a_mp), abs(b_mp))
        if scale_mp == 0 and a_mp == 0 and b_mp == 0:
            lo_str = "0"
            hi_str = "0"
        else:
            eps_safe = mp.mpf("1e-74") * max(mp.mpf(1), scale_mp)
            a_dec = Decimal(mp.nstr(a_mp - eps_safe, 78))
            b_dec = Decimal(mp.nstr(b_mp + eps_safe, 78))
            max_dec = max(abs(a_dec), abs(b_dec))
            exp10 = max_dec.adjusted()
            quant = Decimal(10) ** (exp10 - sig_digits + 1)
            lo_dec = a_dec.quantize(quant, rounding=ROUND_FLOOR)
            hi_dec = b_dec.quantize(quant, rounding=ROUND_CEILING)
            lo_str = str(lo_dec)
            hi_str = str(hi_dec)

    lo_iv = iv_rat(lo_str)
    hi_iv = iv_rat(hi_str)
    assert lo_iv.a <= x.a and x.b <= hi_iv.b, (
        f"Outward rounding verification failed: [{lo_str}, {hi_str}] vs [{x.a}, {x.b}]"
    )

    lo_f = float(x.a)
    while mp.mpf(lo_f) > mp.mpf(x.a):
        lo_f = math.nextafter(lo_f, -math.inf)
    hi_f = float(x.b)
    while mp.mpf(hi_f) < mp.mpf(x.b):
        hi_f = math.nextafter(hi_f, math.inf)

    width = float(x.delta)
    mid_abs = float(abs(x.mid))
    if width == 0.0:
        cert_digits = float(IV_DPS)
    elif mid_abs > 0.0 and not iv_contains_zero(x):
        cert_digits = max(0.0, -math.log10(width / mid_abs))
    else:
        cert_digits = max(0.0, -math.log10(width))

    return {
        "lo": lo_str,
        "hi": hi_str,
        "lo_bound": lo_f,
        "hi_bound": hi_f,
        "mid": float(x.mid),
        "width": width,
        "certified_digits": round(cert_digits, 2),
    }


# =============================================================================
# 2. RIGOROUS GAUSS-LEGENDRE NODES & WEIGHTS + CAUCHY ERROR CONSTANTS
# =============================================================================


def _legendre_val_deriv_iv(n: int, x: IvReal) -> Tuple[IvReal, IvReal]:
    """Evaluate (P_n(x), P'_n(x)) via exact three-term Legendre recurrence."""
    if n == 0:
        return mp.iv.mpf(1), mp.iv.mpf(0)
    if n == 1:
        return x, mp.iv.mpf(1)
    p0, p1 = mp.iv.mpf(1), x
    dp0, dp1 = mp.iv.mpf(0), mp.iv.mpf(1)
    for k in range(1, n):
        c2k1 = mp.iv.mpf(2 * k + 1)
        ck = mp.iv.mpf(k)
        ck1 = mp.iv.mpf(k + 1)
        p2 = (c2k1 * x * p1 - ck * p0) / ck1
        dp2 = c2k1 * p1 + dp0
        p0, p1 = p1, p2
        dp0, dp1 = dp1, dp2
    return p1, dp1


def _legendre_oracle_root(n: int, k: int, dps: int = MP_ORACLE_DPS) -> mp.mpf:
    """Untrusted high-precision Newton oracle for the k-th positive Legendre root."""
    with mp.workdps(dps):
        x = mp.cos(mp.pi * (k - mp.mpf("0.25")) / (n + mp.mpf("0.5")))
        tol = mp.mpf(10) ** (-(dps - 5))
        for _ in range(30):
            p0, p1 = mp.mpf(1), x
            for j in range(1, n):
                p0, p1 = p1, ((2 * j + 1) * x * p1 - j * p0) / (j + 1)
            dp = n * (x * p1 - p0) / (x * x - 1)
            dx = p1 / dp
            x -= dx
            if abs(dx) < tol:
                break
        return x


def iv_gauss_legendre_nodes_weights(order: int) -> Tuple[List[IvReal], List[IvReal]]:
    """
    Compute rigorous interval enclosures of the `order`-point Gauss-Legendre
    quadrature nodes and weights on [-1, 1].
    Each positive node is certified via strict Interval Newton contraction
    N(X) subset int(X) and 0 not in P'_n(X); distinctness of all `order` roots
    is verified in mp.iv.
    """
    active_dps = mp.iv.dps
    gl_key = (order, active_dps)
    if gl_key in _GL_CACHE:
        return _GL_CACHE[gl_key]
    assert order >= 1, f"Gauss-Legendre order must be >= 1, got {order}"

    nodes_hi: List[IvReal] = []
    weights_hi: List[IvReal] = []
    half_n = order // 2

    # Evaluate Legendre 3-term recurrence at boosted internal iv.dps to eliminate
    # polynomial recurrence wrapping, then round outward to active mp.iv.dps.
    orig_iv_dps = active_dps
    work_iv_dps = active_dps + max(30, order)
    try:
        mp.iv.dps = work_iv_dps
        one = mp.iv.mpf(1)
        two = mp.iv.mpf(2)

        for k in range(1, half_n + 1):
            x_mid = _legendre_oracle_root(order, k, dps=work_iv_dps + 15)
            rad = mp.mpf("1e-70")
            certified = False
            X = None
            with mp.workdps(work_iv_dps + 15):
                for _ in range(35):
                    lo = max(mp.mpf("0"), x_mid - rad)
                    hi = min(mp.mpf("1") - mp.mpf("1e-30"), x_mid + rad)
                    if lo >= hi:
                        rad *= 4
                        continue
                    X_cand = iv_from_endpoints(lo, hi)
                    p_mid, _ = _legendre_val_deriv_iv(order, iv_point(x_mid))
                    _, dp_box = _legendre_val_deriv_iv(order, X_cand)
                    if not iv_contains_zero(dp_box):
                        N_box = iv_point(x_mid) - p_mid / dp_box
                        if X_cand.a < N_box.a and N_box.b < X_cand.b:
                            X = N_box
                            for _ in range(2):
                                m_pt = mp.mpf(X.mid)
                                pm, _ = _legendre_val_deriv_iv(order, iv_point(m_pt))
                                _, dpb = _legendre_val_deriv_iv(order, X)
                                N_next = iv_point(m_pt) - pm / dpb
                                X = iv_intersect(X, N_next)
                            certified = True
                            break
                    rad *= 4
            if not certified or X is None:
                raise RuntimeError(f"Interval Newton failed for GL node k={k}, order={order}")

            _, dp_X = _legendre_val_deriv_iv(order, X)
            w_k = two / ((one - (X ** 2)) * (dp_X ** 2))
            nodes_hi.append(-X)
            weights_hi.append(w_k)
            nodes_hi.append(X)
            weights_hi.append(w_k)

        if order % 2 == 1:
            x0 = mp.iv.mpf(0)
            p0, dp0 = _legendre_val_deriv_iv(order, x0)
            assert iv_contains_zero(p0) and not iv_contains_zero(dp0)
            w0 = two / (dp0 ** 2)
            nodes_hi.append(x0)
            weights_hi.append(w0)
    finally:
        mp.iv.dps = orig_iv_dps

    # Outward rounding from work_iv_dps to active mp.iv.dps (IV_DPS = 65)
    zero_iv = mp.iv.mpf(0)
    nodes = [x + zero_iv for x in nodes_hi]
    weights = [w + zero_iv for w in weights_hi]
    two = mp.iv.mpf(2)

    pairs = sorted(zip(nodes, weights), key=lambda p: p[0].mid)
    nodes_sorted = [p[0] for p in pairs]
    weights_sorted = [p[1] for p in pairs]

    # Certify all `order` roots are strictly ordered (hence all roots of P_n found)
    for i in range(len(nodes_sorted) - 1):
        assert iv_lt(nodes_sorted[i], nodes_sorted[i + 1]), (
            f"GL nodes not strictly separated at i={i}, order={order}"
        )
    # Verify quadrature weight sum encloses 2
    assert iv_contains_zero(sum(weights_sorted, mp.iv.mpf(0)) - two), (
        f"GL weight sum does not enclose 2 for order={order}"
    )

    _GL_CACHE[gl_key] = (nodes_sorted, weights_sorted)
    return nodes_sorted, weights_sorted


def iv_gl_cauchy_constant(n: int) -> IvReal:
    """
    Exact interval enclosure of the Gauss-Legendre Cauchy error constant:
      C_n = (n!)^4 / ((2n+1) * ((2n)!)^2)
    such that for any f analytic on {u : dist(u, [-1, 1]) <= R_u} with |f| <= M,
      |int_{-1}^1 f(u) du - Q_n(f)| <= C_n * 2 * (2 / R_u)^{2n} * M.
    """
    key = (n, mp.iv.dps)
    if key in _GL_ERR_CONST_CACHE:
        return _GL_ERR_CONST_CACHE[key]
    prod = mp.iv.mpf(1)
    for k in range(1, n + 1):
        ratio = mp.iv.mpf(k) / mp.iv.mpf(n + k)
        prod = prod * (ratio * ratio)
    cn = prod / mp.iv.mpf(2 * n + 1)
    _GL_ERR_CONST_CACHE[key] = cn
    return cn


def iv_gl_error_bound(n: int, half_len: IvReal, R_u: IvReal, M_bound: IvReal) -> IvReal:
    """
    Rigorous upper bound on |int_a^b f(t) dt - Q_n(f)| where [a,b] = [mid-r, mid+r],
    r = half_len, and |f(mid + r*u)| <= M_bound on {dist(u, [-1,1]) <= R_u}.
    """
    cn = iv_gl_cauchy_constant(n)
    two = mp.iv.mpf(2)
    return half_len * two * cn * ((two / R_u) ** (2 * n)) * M_bound


# =============================================================================
# 3. PRIMITIVE CHARACTERS, ROOT NUMBER, GAMMA/DIGAMMA, HURWITZ ZETA, XI_CHI
# =============================================================================


def iv_character_val(spec: CharacterSpec, n: int) -> IvComplex:
    """Exact interval enclosure of primitive Dirichlet character chi(n)."""
    r = n % spec.q
    if spec.q == 1:
        return mp.iv.mpc(mp.iv.mpf(1), mp.iv.mpf(0))
    if spec.name == "chi_m3":
        v = 0 if r == 0 else (1 if r == 1 else -1)
        return mp.iv.mpc(mp.iv.mpf(v), mp.iv.mpf(0))
    if spec.name == "chi_m4":
        v = 0 if r % 2 == 0 else (1 if r == 1 else -1)
        return mp.iv.mpc(mp.iv.mpf(v), mp.iv.mpf(0))
    if spec.name == "chi_5_real":
        v = {0: 0, 1: 1, 2: -1, 3: -1, 4: 1}[r]
        return mp.iv.mpc(mp.iv.mpf(v), mp.iv.mpf(0))
    if spec.name == "chi_5_1":
        re_map = {0: 0, 1: 1, 2: 0, 3: 0, 4: -1}
        im_map = {0: 0, 1: 0, 2: 1, 3: -1, 4: 0}
        return mp.iv.mpc(mp.iv.mpf(re_map[r]), mp.iv.mpf(im_map[r]))
    if spec.name == "chi_7_1":
        if r == 0:
            return mp.iv.mpc(mp.iv.mpf(0), mp.iv.mpf(0))
        exps = {1: 0, 3: 1, 2: 2, 6: 3, 4: 4, 5: 5}
        k = exps[r] % 3
        if k == 0:
            return mp.iv.mpc(mp.iv.mpf(1), mp.iv.mpf(0))
        half = mp.iv.mpf(-1) / mp.iv.mpf(2)
        s3_2 = mp.iv.sqrt(mp.iv.mpf(3)) / mp.iv.mpf(2)
        return mp.iv.mpc(half, s3_2 if k == 1 else -s3_2)
    raise ValueError(f"Unknown character {spec.name}")


def iv_gauss_sum(spec: CharacterSpec) -> IvComplex:
    """Rigorous interval enclosure of the Gauss sum tau(chi)."""
    if spec.q == 1:
        return mp.iv.mpc(mp.iv.mpf(1), mp.iv.mpf(0))
    s = mp.iv.mpc(mp.iv.mpf(0), mp.iv.mpf(0))
    two_pi_q = mp.iv.mpf(2) * mp.iv.pi / mp.iv.mpf(spec.q)
    for r in range(1, spec.q):
        c = iv_character_val(spec, r)
        if not iv_c_contains_zero(c):
            ang = two_pi_q * mp.iv.mpf(r)
            zeta_q = mp.iv.mpc(mp.iv.cos(ang), mp.iv.sin(ang))
            s = s + c * zeta_q
    return s


def iv_root_number(spec: CharacterSpec) -> IvComplex:
    """Rigorous interval enclosure of root number eps(chi) = tau(chi)/(i^a sqrt(q))."""
    if spec.q == 1:
        return mp.iv.mpc(mp.iv.mpf(1), mp.iv.mpf(0))
    tau = iv_gauss_sum(spec)
    ia = mp.iv.mpc(0, 1) if spec.a == 1 else mp.iv.mpc(1, 0)
    denom = ia * mp.iv.sqrt(mp.iv.mpf(spec.q))
    eps = tau / denom
    # Certify |eps|^2 encloses 1
    assert iv_contains_zero(iv_abs_sq(eps) - mp.iv.mpf(1)), (
        f"Root number unitarity check failed for {spec.name}: {eps}"
    )
    return eps


def iv_gamma_digamma_trigamma(
    w_iv: IvVal, R0: int = 36, K: int = 48
) -> Tuple[IvComplex, IvComplex, IvComplex]:
    """
    Rigorous interval enclosures of (Gamma(w), psi(w), psi'(w)) via upward shift
    to Re(W) >= R0 and Stirling / Euler-Maclaurin expansions with exact remainder
    bounds. Safe for real, complex, and real-axis-straddling intervals.
    """
    dps = _ensure_bernoulli(K)
    w = iv_to_c(w_iv)
    re_lo = mp.mpf(w.real.a)
    M = max(0, int(mp.ceil(R0 - re_lo)))

    zero = mp.iv.mpf(0)
    one = mp.iv.mpf(1)
    two = mp.iv.mpf(2)
    half = one / two
    shift_prod = mp.iv.mpc(one, zero)
    shift_psi = mp.iv.mpc(zero, zero)
    shift_psi1 = mp.iv.mpc(zero, zero)
    for k in range(M):
        wk = w + mp.iv.mpf(k)
        assert iv_pos(iv_abs_sq(wk)), f"Gamma/Digamma pole hit at w+{k}={wk}"
        shift_prod = shift_prod * wk
        inv_wk = one / wk
        shift_psi = shift_psi + inv_wk
        shift_psi1 = shift_psi1 + iv_csq(inv_wk)

    W = w + mp.iv.mpf(M)
    assert iv_pos(W.real), f"Shifted W must have Re(W) > 0, got {W}"
    log_W = mp.iv.log(W)
    inv_W = one / W
    inv_W2 = iv_csq(inv_W)

    lg_W = (W - half) * log_W - W + half * mp.iv.log(two * mp.iv.pi)
    psi_W = log_W - inv_W / two
    psi1_W = inv_W + inv_W2 / two

    pow_odd = inv_W   # W^{-(2m-1)}
    pow_even = inv_W2 # W^{-2m}
    for m in range(1, K + 1):
        b = _BERNOULLI_IV[(m, dps)]
        lg_W = lg_W + (b / mp.iv.mpf(2 * m * (2 * m - 1))) * pow_odd
        psi_W = psi_W - (b / mp.iv.mpf(2 * m)) * pow_even
        psi1_W = psi1_W + b * (pow_even * inv_W)
        if m < K:
            pow_odd = pow_odd * inv_W2
            pow_even = pow_even * inv_W2

    W_abs_sq_lo = mp.mpf(iv_abs_sq(W).a)
    W_abs_lo = mp.iv.mpf(mp.iv.sqrt(mp.iv.mpf(W_abs_sq_lo)).a)
    rem_lg = (
        (mp.iv.pi / two) * _BERNOULLI_ABS_IV[(K, dps)] / (mp.iv.mpf(2 * K) * (W_abs_lo ** (2 * K - 1)))
    ).b
    rem0 = (_BERNOULLI_ABS_IV[(K, dps)] / (W_abs_lo ** (2 * K))).b
    rem1 = (mp.iv.mpf(2 * K + 1) * _BERNOULLI_ABS_IV[(K, dps)] / (W_abs_lo ** (2 * K + 1))).b

    err_lg = mp.iv.mpc(mp.iv.mpf([-rem_lg, rem_lg]), mp.iv.mpf([-rem_lg, rem_lg]))
    err0 = mp.iv.mpc(mp.iv.mpf([-rem0, rem0]), mp.iv.mpf([-rem0, rem0]))
    err1 = mp.iv.mpc(mp.iv.mpf([-rem1, rem1]), mp.iv.mpf([-rem1, rem1]))

    gamma_W = mp.iv.exp(lg_W + err_lg)
    gamma_w = gamma_W / shift_prod
    psi_w = (psi_W + err0) - shift_psi
    psi1_w = (psi1_W + err1) + shift_psi1
    return gamma_w, psi_w, psi1_w


def iv_digamma_and_trigamma(w_iv: IvVal, R0: int = 36, K: int = 48) -> Tuple[IvComplex, IvComplex]:
    """Rigorous interval enclosures of (psi(w), psi'(w))."""
    _, psi_w, psi1_w = iv_gamma_digamma_trigamma(w_iv, R0=R0, K=K)
    return psi_w, psi1_w


# Order-2 Taylor jet arithmetic: A = (a0, a1, a2) representing a0 + a1*eps + a2*eps^2 mod eps^3
Jet2 = Tuple[IvComplex, IvComplex, IvComplex]


def _jet_add(A: Jet2, B: Jet2) -> Jet2:
    return (A[0] + B[0], A[1] + B[1], A[2] + B[2])


def _jet_scale(A: Jet2, c: IvVal) -> Jet2:
    return (A[0] * c, A[1] * c, A[2] * c)


def _jet_mul(A: Jet2, B: Jet2) -> Jet2:
    return (
        A[0] * B[0],
        A[0] * B[1] + A[1] * B[0],
        A[0] * B[2] + A[1] * B[1] + A[2] * B[0],
    )


def _jet_inv(B: Jet2) -> Jet2:
    b0, b1, b2 = B
    assert iv_pos(iv_abs_sq(b0)), f"Jet inversion singular at b0={b0}"
    u0 = mp.iv.mpf(1) / b0
    u0_sq = iv_csq(u0)
    u1 = -(b1 * u0_sq)
    u2 = ((b1 * b1) * u0 - b2) * u0_sq
    return (u0, u1, u2)


def _regularized_integral_term(s: IvComplex, A: IvReal, LA: IvReal) -> Jet2:
    """
    Compute the order-2 jet in s of (A^{1-s} - 1) / (s - 1), which is ENTIRE in s
    (smoothly handling s = 1 without any pole!).
    """
    half = mp.iv.mpf(1) / mp.iv.mpf(2)
    one = mp.iv.mpf(1)
    zero_c = mp.iv.mpc(0, 0)
    delta = s - one
    delta_abs_ub = iv_abs(delta).b
    if delta_abs_ub == 0:
        # Exact s == 1: (A^{-eps} - 1) / eps = -LA + (LA^2/2) eps - (LA^3/6) eps^2
        # Wait: (A^{1-(1+eps)} - 1) / ((1+eps)-1) = (A^{-eps} - 1)/eps
        six = mp.iv.mpf(6)
        return (
            iv_to_c(-LA),
            iv_to_c(half * (LA ** 2)),
            iv_to_c(-(LA ** 3) / six),
        )
    if float(delta_abs_ub) < 0.15:
        # Power series in delta + eps: (e^{-(delta+eps)*LA} - 1) / (delta+eps)
        # = sum_{k=0}^{P} (-LA)^{k+1}/(k+1)! * (delta + eps)^k
        P = 42
        c0 = zero_c
        c1 = zero_c
        c2 = zero_c
        # First compute (-LA)^{k+1} / (k+1)! iteratively
        pow_mLA = -LA
        fact_inv = one
        d_jet: Jet2 = (one, zero_c, zero_c)
        step_jet: Jet2 = (delta, iv_to_c(one), zero_c)
        for k in range(P + 1):
            term = _jet_scale(d_jet, pow_mLA * fact_inv)
            c0 = c0 + term[0]
            c1 = c1 + term[1]
            c2 = c2 + term[2]
            if k < P:
                pow_mLA = pow_mLA * (-LA)
                fact_inv = fact_inv / mp.iv.mpf(k + 2)
                d_jet = _jet_mul(d_jet, step_jet)
        # Rigorous tail bound on |delta| <= 0.15 for orders k >= P+1
        r_ub = mp.iv.mpf(delta_abs_ub)
        # |coeff_{P+1}| = LA^{P+2}/(P+2)!; ratio <= r_ub * LA / (P+3)
        tail_0 = (LA ** (P + 2)) * (r_ub ** (P + 1)) * fact_inv / mp.iv.mpf(P + 2)
        ratio = r_ub * LA / mp.iv.mpf(P + 3)
        assert float(ratio.b) < 0.5, f"Regularized integral series ratio too large: {ratio}"
        geom = one / (one - ratio)
        rem0 = (tail_0 * geom).b
        rem1 = (mp.iv.mpf(P + 1) * (LA ** (P + 2)) * (r_ub ** P) * fact_inv / mp.iv.mpf(P + 2) * (one / ((one - ratio) ** 2))).b
        rem2 = (mp.iv.mpf((P + 1) * P // 2) * (LA ** (P + 2)) * (r_ub ** max(0, P - 1)) * fact_inv / mp.iv.mpf(P + 2) * (one / ((one - ratio) ** 3))).b
        return (
            c0 + mp.iv.mpc(mp.iv.mpf([-rem0, rem0]), mp.iv.mpf([-rem0, rem0])),
            c1 + mp.iv.mpc(mp.iv.mpf([-rem1, rem1]), mp.iv.mpf([-rem1, rem1])),
            c2 + mp.iv.mpc(mp.iv.mpf([-rem2, rem2]), mp.iv.mpf([-rem2, rem2])),
        )

    A_pow_1ms = mp.iv.exp((one - s) * LA)
    num = (A_pow_1ms - one, -LA * A_pow_1ms, (half * (LA ** 2)) * A_pow_1ms)
    den = (delta, iv_to_c(one), zero_c)
    return _jet_mul(num, _jet_inv(den))


def iv_hurwitz_zeta_jets(
    s_iv: IvVal,
    alpha_iv: IvReal,
    M_base: int = 60,
    K: int = 46,
    regularized: bool = False,
    log_cache_key: Optional[Tuple[int, int]] = None,
) -> Tuple[IvComplex, IvComplex, IvComplex]:
    """
    Rigorous interval enclosures of (zeta(s, alpha), d/ds zeta(s, alpha), d^2/ds^2 zeta(s, alpha))
    via Euler-Maclaurin summation of order 2K with explicit integral remainder bounds.
    If regularized=True, returns the pole-subtracted jet of zeta(s, alpha) - 1/(s - 1),
    which is entire in s (used for L(s, chi) at s = 1 when sum chi(r) = 0).
    """
    dps = _ensure_bernoulli(K)
    s = iv_to_c(s_iv)
    alpha = mp.iv.mpf(alpha_iv)
    assert iv_pos(alpha) and alpha.b <= 1, f"alpha must lie in (0, 1], got {alpha}"

    s_abs_ub = iv_abs(s).b
    M = max(M_base, int(0.58 * (float(s_abs_ub) + 2 * K)) + 4)

    one = mp.iv.mpf(1)
    two = mp.iv.mpf(2)
    half = one / two
    zero_c = mp.iv.mpc(0, 0)

    logs_list: Optional[List[IvReal]] = None
    if log_cache_key is not None:
        ckey = (log_cache_key[0], log_cache_key[1], M, dps)
        if ckey not in _HURWITZ_LOG_CACHE:
            _HURWITZ_LOG_CACHE[ckey] = [mp.iv.log(mp.iv.mpf(n) + alpha) for n in range(M)]
        logs_list = _HURWITZ_LOG_CACHE[ckey]

    sum0, sum1, sum2 = zero_c, zero_c, zero_c
    for n in range(M):
        L = logs_list[n] if logs_list is not None else mp.iv.log(mp.iv.mpf(n) + alpha)
        p0 = mp.iv.exp(-s * L)
        sum0 = sum0 + p0
        sum1 = sum1 - L * p0
        sum2 = sum2 + (half * (L ** 2)) * p0

    A = mp.iv.mpf(M) + alpha
    LA = mp.iv.log(A)
    if regularized:
        term_int = _regularized_integral_term(s, A, LA)
    else:
        assert iv_pos(iv_abs_sq(s - one)), f"Hurwitz zeta pole at s={s}"
        A_pow_1ms = mp.iv.exp((one - s) * LA)
        num_int = (A_pow_1ms, -LA * A_pow_1ms, (half * (LA ** 2)) * A_pow_1ms)
        den_int = (s - one, iv_to_c(one), zero_c)
        term_int = _jet_mul(num_int, _jet_inv(den_int))

    A_pow_ms = mp.iv.exp(-s * LA)
    base_Ams: Jet2 = (A_pow_ms, -LA * A_pow_ms, (half * (LA ** 2)) * A_pow_ms)
    term_half = _jet_scale(base_Ams, half)

    inv_A = one / A
    inv_A2 = inv_A * inv_A
    poch: Jet2 = (s, iv_to_c(one), zero_c)
    inv_fact = one
    pow_inv_A = inv_A
    em_sum: Jet2 = (zero_c, zero_c, zero_c)

    for m in range(1, K + 1):
        inv_fact = inv_fact / mp.iv.mpf((2 * m - 1) * (2 * m))
        coeff = _BERNOULLI_IV[(m, dps)] * inv_fact * pow_inv_A
        em_sum = _jet_add(em_sum, _jet_scale(poch, coeff))
        poch = _jet_mul(poch, (s + mp.iv.mpf(2 * m - 1), iv_to_c(one), zero_c))
        if m < K:
            poch = _jet_mul(poch, (s + mp.iv.mpf(2 * m), iv_to_c(one), zero_c))
            pow_inv_A = pow_inv_A * inv_A2

    em_term = _jet_mul(em_sum, base_Ams)
    total = _jet_add(_jet_add((sum0, sum1, sum2), term_int), _jet_add(term_half, em_term))

    # Rigorous Euler-Maclaurin remainder bounds
    N_jet = _jet_scale(poch, inv_fact)
    N0_ub = iv_abs(N_jet[0]).b
    N1_ub = iv_abs(N_jet[1]).b
    N2_ub = 2 * iv_abs(N_jet[2]).b

    sigma_lo = mp.iv.mpf(s.real.a)
    mu_lo = sigma_lo + mp.iv.mpf(2 * K - 1)
    assert iv_pos(mu_lo), f"Euler-Maclaurin exponent mu_lo <= 0: {mu_lo}"
    A_tail = mp.iv.exp((one - sigma_lo - mp.iv.mpf(2 * K)) * LA)
    pref = _BERNOULLI_ABS_IV[(K, dps)] * A_tail
    I0_ub = (pref / mu_lo).b
    I1_ub = (pref * (LA / mu_lo + one / (mu_lo ** 2))).b
    I2_ub = (pref * ((LA ** 2) / mu_lo + two * LA / (mu_lo ** 2) + two / (mu_lo ** 3))).b

    rem0 = (mp.iv.mpf(N0_ub) * mp.iv.mpf(I0_ub)).b
    rem1 = (mp.iv.mpf(N1_ub) * mp.iv.mpf(I0_ub) + mp.iv.mpf(N0_ub) * mp.iv.mpf(I1_ub)).b
    rem2_full = (
        mp.iv.mpf(N2_ub) * mp.iv.mpf(I0_ub)
        + two * mp.iv.mpf(N1_ub) * mp.iv.mpf(I1_ub)
        + mp.iv.mpf(N0_ub) * mp.iv.mpf(I2_ub)
    ).b
    rem2_half = (mp.iv.mpf(rem2_full) / two).b

    z0 = total[0] + mp.iv.mpc(mp.iv.mpf([-rem0, rem0]), mp.iv.mpf([-rem0, rem0]))
    z1 = total[1] + mp.iv.mpc(mp.iv.mpf([-rem1, rem1]), mp.iv.mpf([-rem1, rem1]))
    z2 = two * (total[2] + mp.iv.mpc(mp.iv.mpf([-rem2_half, rem2_half]), mp.iv.mpf([-rem2_half, rem2_half])))
    return z0, z1, z2


def _iv_lambda_s_jets(
    spec: CharacterSpec,
    s_iv: IvComplex,
    conjugate_chi: bool = False,
) -> Jet2:
    """
    Compute order-2 Taylor jet in s of Lambda(s, chi) (or Lambda(s, conj(chi))).
    Requires Re(w) > 0 where w = s/2 + 1 (q=1) or w = (s + a)/2 (q > 1).
    """
    one = mp.iv.mpf(1)
    two = mp.iv.mpf(2)
    half = one / two
    eighth = one / mp.iv.mpf(8)
    zero_c = mp.iv.mpc(0, 0)

    if spec.q == 1:
        w = s_iv / two + one
        assert iv_pos(w.real), f"Gamma argument w={w} must satisfy Re(w) > 0"
        gamma_w, psi_w, psi1_w = iv_gamma_digamma_trigamma(w)
        gamma_jet: Jet2 = (
            gamma_w,
            gamma_w * (half * psi_w),
            gamma_w * (eighth * (iv_csq(psi_w) + psi1_w)),
        )
        log_pi = mp.iv.log(mp.iv.pi)
        pi_pow = mp.iv.exp(-half * s_iv * log_pi)
        c_pi = -half * log_pi
        pi_jet: Jet2 = (pi_pow, pi_pow * c_pi, pi_pow * (half * (c_pi ** 2)))
        lin_jet: Jet2 = (s_iv - one, iv_to_c(one), zero_c)
        z0, z1, z2 = iv_hurwitz_zeta_jets(s_iv, one, regularized=True, log_cache_key=(1, 1))
        zeta_reg_jet: Jet2 = (z0, z1, z2 / two)
        # (s - 1) * zeta(s) = (s - 1) * zeta_reg(s, 1) + 1 (entire at s = 1!)
        s_minus_1_zeta = _jet_add(_jet_mul(lin_jet, zeta_reg_jet), (iv_to_c(one), zero_c, zero_c))
        return _jet_mul(pi_jet, _jet_mul(gamma_jet, s_minus_1_zeta))

    q = spec.q
    a = spec.a
    w = (s_iv + mp.iv.mpf(a)) / two
    assert iv_pos(w.real), f"Gamma argument w={w} must satisfy Re(w) > 0"
    gamma_w, psi_w, psi1_w = iv_gamma_digamma_trigamma(w)
    gamma_jet = (
        gamma_w,
        gamma_w * (half * psi_w),
        gamma_w * (eighth * (iv_csq(psi_w) + psi1_w)),
    )

    q_mp = mp.iv.mpf(q)
    log_q_pi = mp.iv.log(q_mp / mp.iv.pi)
    qpi_pow = mp.iv.exp(w * log_q_pi)
    c_qpi = half * log_q_pi
    qpi_jet: Jet2 = (qpi_pow, qpi_pow * c_qpi, qpi_pow * (half * (c_qpi ** 2)))

    # L(s, chi) = q^{-s} sum_{r=1}^{q-1} chi(r) * zeta_reg(s, r/q)
    S0, S1, S2 = zero_c, zero_c, zero_c
    for r in range(1, q):
        c = iv_character_val(spec, r)
        if conjugate_chi:
            c = iv_conj(c)
        if iv_c_contains_zero(c) and c.real.delta == 0 and c.imag.delta == 0:
            continue
        z0, z1, z2 = iv_hurwitz_zeta_jets(
            s_iv, mp.iv.mpf(r) / q_mp, regularized=True, log_cache_key=(q, r)
        )
        S0 = S0 + c * z0
        S1 = S1 + c * z1
        S2 = S2 + c * z2

    log_q = mp.iv.log(q_mp)
    q_ms = mp.iv.exp(-s_iv * log_q)
    qms_jet: Jet2 = (q_ms, -log_q * q_ms, (half * (log_q ** 2)) * q_ms)
    S_jet: Jet2 = (S0, S1, S2 / two)
    L_jet = _jet_mul(qms_jet, S_jet)
    return _jet_mul(_jet_mul(qpi_jet, gamma_jet), L_jet)


def iv_eps_inv_sqrt(spec: CharacterSpec) -> IvComplex:
    """
    Rigorous enclosure of u_chi = eps(chi)^(-1/2) with branch sign chosen so
    Re(xi_chi(0)) > 0 when xi_chi(0) != 0.
    """
    if spec.name in _EPS_INV_SQRT_CACHE:
        return _EPS_INV_SQRT_CACHE[spec.name]
    if spec.q == 1:
        u = mp.iv.mpc(mp.iv.mpf(1), mp.iv.mpf(0))
        _EPS_INV_SQRT_CACHE[spec.name] = u
        return u

    eps = iv_root_number(spec)
    inv_eps = mp.iv.mpf(1) / eps
    # If inv_eps is near -1 (on branch cut), compute sqrt(-inv_eps)*i
    if iv_neg(inv_eps.real) and iv_contains_zero(inv_eps.imag):
        u = iv_csqrt(-inv_eps) * mp.iv.mpc(0, 1)
    else:
        u = iv_csqrt(inv_eps)

    # Verify u^2 * eps encloses 1
    chk = iv_csq(u) * eps
    assert iv_contains_zero(chk.real - mp.iv.mpf(1)) and iv_contains_zero(chk.imag), (
        f"eps^(-1/2) identity failed for {spec.name}: u^2*eps={chk}"
    )

    # Fix branch sign so Re(xi_chi(0)) > 0
    lam0 = _iv_lambda_s_jets(spec, mp.iv.mpc(mp.iv.mpf(1) / mp.iv.mpf(2), mp.iv.mpf(0)))[0]
    val0 = u * lam0
    if iv_neg(val0.real):
        u = -u
    assert iv_pos((u * lam0).real), f"xi_chi(0) sign non-positive for {spec.name}: {u * lam0}"
    _EPS_INV_SQRT_CACHE[spec.name] = u
    return u


def iv_xi_chi_and_derivs(
    spec: CharacterSpec, z_iv: IvVal
) -> Tuple[IvComplex, IvComplex, IvComplex]:
    """
    Rigorous interval enclosures of (xi_chi(z), xi'_chi(z), xi''_chi(z)).
    Uses the exact functional equation Lambda(s, chi) = eps(chi) * Lambda(1-s, conj(chi))
    whenever Im(z) > 0 for q > 1 (or Re(s) < -1 for q = 1), completely avoiding
    Gamma poles at trivial zeros (e.g., s = 0, -1).
    """
    z = iv_to_c(z_iv)
    u = iv_eps_inv_sqrt(spec)
    half = mp.iv.mpf(1) / mp.iv.mpf(2)
    one = mp.iv.mpf(1)
    I = mp.iv.mpc(0, 1)

    # s = 1/2 + i*z = (1/2 - Im(z)) + i * Re(z)
    s = mp.iv.mpc(half, mp.iv.mpf(0)) + I * z

    use_dual = False
    if spec.q == 1:
        # For q=1, Lambda(s) uses w = s/2 + 1 so direct formula is pole-free for Re(s) > -2
        if iv_lt(s.real, mp.iv.mpf(-1)):
            use_dual = True
    else:
        # For q > 1, whenever Re(s) < 1/2 (i.e. Im(z) > 0), use s' = 1 - s with conj(chi)
        if iv_pos(z.imag):
            use_dual = True

    if not use_dual:
        lam_jet = _iv_lambda_s_jets(spec, s, conjugate_chi=False)
        xi0 = u * lam_jet[0]
        xi1 = I * u * lam_jet[1]
        xi2 = -(u * (mp.iv.mpf(2) * lam_jet[2]))
        return xi0, xi1, xi2
    else:
        s_dual = mp.iv.mpc(one, mp.iv.mpf(0)) - s
        lam_jet = _iv_lambda_s_jets(spec, s_dual, conjugate_chi=True)
        u_bar = iv_conj(u)
        xi0 = u_bar * lam_jet[0]
        xi1 = -I * u_bar * lam_jet[1]
        xi2 = -(u_bar * (mp.iv.mpf(2) * lam_jet[2]))
        return xi0, xi1, xi2


# =============================================================================
# 4. ARCHIMEDEAN TAIL Gamma(0, 2T) AND X-SPACE FUNCTIONAL iv_A_inf_xspace
# =============================================================================


def iv_gammainc_0(a_iv: IvReal) -> IvReal:
    """
    Rigorous monotone enclosure of Gamma(0, a) = int_a^infty exp(-t)/t dt for a > 0.
    Uses strict anti-monotonicity in a and the exact alternating power series
    Gamma(0, a) = -euler - ln(a) - sum_{k=1}^K (-a)^k / (k * k!) with explicit tail.
    """
    a_iv = mp.iv.mpf(a_iv)
    assert iv_pos(a_iv), f"iv_gammainc_0 requires a > 0, got {a_iv}"

    def _enclose_point(a_pt: mp.mpf) -> IvReal:
        if a_pt >= 190:
            a_p = iv_point(a_pt)
            ub = (mp.iv.exp(-a_p) / a_p).b
            return iv_from_endpoints(mp.mpf(0), ub)
        orig_dps = mp.iv.dps
        work_dps = orig_dps + max(15, int(float(a_pt) / 2.0) + 15)
        try:
            mp.iv.dps = work_dps
            a_p = iv_point(a_pt)
            K = max(80, int(3.5 * float(a_pt)) + 90)
            s = -mp.iv.euler - mp.iv.log(a_p)
            term = mp.iv.mpf(1)
            for k in range(1, K + 1):
                term = term * (-a_p) / mp.iv.mpf(k)
                s = s - term / mp.iv.mpf(k)
            next_abs = abs(term) * a_p / mp.iv.mpf((K + 1) * (K + 1))
            denom = mp.iv.mpf(1) - a_p / mp.iv.mpf(K + 2)
            assert iv_pos(denom)
            rem = (next_abs / denom).b
            s_out = s + mp.iv.mpf([-rem, rem])
        finally:
            mp.iv.dps = orig_dps
        return s_out + mp.iv.mpf(0)

    e_hi = _enclose_point(mp.mpf(a_iv.a))
    e_lo = _enclose_point(mp.mpf(a_iv.b)) if a_iv.b != a_iv.a else e_hi
    return iv_from_endpoints(e_lo.a, e_hi.b)


def iv_bernoulli_kernel_circle_bound(r0: IvReal, terms: int = 32) -> IvReal:
    """
    Rigorous upper bound on |2y / (1 - exp(-2y))| for |y| = r0 < pi via
    1 + r0 + sum_{k=1}^{terms} (|B_{2k}| / (2k)!) * (2*r0)^{2k} + geometric tail.
    """
    dps = _ensure_bernoulli(terms)
    two_r0 = mp.iv.mpf(2) * r0
    two_pi = mp.iv.mpf(2) * mp.iv.pi
    ratio = two_r0 / two_pi
    assert iv_lt(ratio, mp.iv.mpf(1)), f"r0={r0} must satisfy 2*r0 < 2*pi"

    total = mp.iv.mpf(1) + r0
    inv_fact = mp.iv.mpf(1)
    pow_2r = two_r0 * two_r0
    for k in range(1, terms + 1):
        inv_fact = inv_fact / mp.iv.mpf((2 * k - 1) * (2 * k))
        total = total + _BERNOULLI_ABS_IV[(k, dps)] * inv_fact * pow_2r
        if k < terms:
            pow_2r = pow_2r * two_r0 * two_r0

    # For all k >= terms+1: |B_{2k}|/(2k)! = 2*zeta(2k)/(2*pi)^{2k} <= (pi^2/3)/(2*pi)^{2k}
    ratio_sq = ratio * ratio
    tail_first = (mp.iv.pi ** 2 / mp.iv.mpf(3)) * (ratio ** (2 * terms + 2))
    tail = tail_first / (mp.iv.mpf(1) - ratio_sq)
    return mp.iv.mpf((total + tail).b)


def iv_A_inf_xspace(
    spec: CharacterSpec,
    h0: IvReal,
    h_even_maclaurin: Sequence[IvReal],
    M_g_r0: IvReal,
    r0_mac: IvReal,
    y0: IvReal,
    T_max: IvReal,
    yq: Sequence[IvReal],
    wq: Sequence[IvReal],
    h_even_yq: Sequence[IvReal],
    quad_err_bound: IvReal,
) -> IvReal:
    """
    Rigorous enclosure of the x-space archimedean functional:
      A_inf(h; a_chi) = int_0^T ( h(0)*exp(-2y)/y - (h(y)+h(-y))*exp(-(1/2+a)*y)/(1-exp(-2y)) ) dy
                        + h(0) * Gamma(0, 2*T).
    Splits [0, T] at y0:
      - On [0, y0]: integrates the Maclaurin Taylor series of the removable-singularity
        integrand F(y) = B(y)/y with explicit Cauchy remainder bound on |y| = r0_mac.
      - On [y0, T]: sums interval Gauss-Legendre quadrature with explicit remainder bound.
      - Tail on [T, infty): h(0) * iv_gammainc_0(2*T).
    """
    a_par = mp.iv.mpf(spec.a)
    one = mp.iv.mpf(1)
    two = mp.iv.mpf(2)
    half = one / two
    M_deg = len(h_even_maclaurin) - 1
    assert M_deg >= 2, "Maclaurin series degree must be >= 2"
    dps = _ensure_bernoulli(max(1, M_deg // 2))

    # Build Taylor coefficients up to degree M_deg of:
    #   E1(y) = exp(-2y)
    #   E3(y) = exp(-(1/2 + a)*y)
    #   K_ber(y) = 2y / (1 - exp(-2y)) = 1 + y + sum_{k>=1} B_{2k}/(2k)! (2y)^{2k}
    E1 = [mp.iv.mpf(0)] * (M_deg + 1)
    E3 = [mp.iv.mpf(0)] * (M_deg + 1)
    K_ber = [mp.iv.mpf(0)] * (M_deg + 1)
    c1 = -two
    c3 = -(half + a_par)
    E1[0] = one
    E3[0] = one
    for m in range(1, M_deg + 1):
        E1[m] = E1[m - 1] * c1 / mp.iv.mpf(m)
        E3[m] = E3[m - 1] * c3 / mp.iv.mpf(m)

    K_ber[0] = one
    K_ber[1] = one
    inv_fact = one
    pow2 = mp.iv.mpf(4)
    for k in range(1, M_deg // 2 + 1):
        inv_fact = inv_fact / mp.iv.mpf((2 * k - 1) * (2 * k))
        K_ber[2 * k] = _BERNOULLI_IV[(k, dps)] * inv_fact * pow2
        pow2 = pow2 * mp.iv.mpf(4)

    # Product P(y) = g(y) * E3(y) * K_ber(y) truncated to degree M_deg
    gE3 = [mp.iv.mpf(0)] * (M_deg + 1)
    for i in range(M_deg + 1):
        gi = h_even_maclaurin[i]
        for j in range(M_deg + 1 - i):
            gE3[i + j] = gE3[i + j] + gi * E3[j]

    P = [mp.iv.mpf(0)] * (M_deg + 1)
    for i in range(M_deg + 1):
        vi = gE3[i]
        for j in range(M_deg + 1 - i):
            P[i + j] = P[i + j] + vi * K_ber[j]

    # B(y) = h0 * E1(y) - (1/2) * P(y) = sum_{m>=1} b_m y^m
    B0 = h0 * E1[0] - half * P[0]
    assert iv_contains_zero(B0), f"Archimedean 1/y singularity failed to cancel: B0={B0}"

    mac_int = mp.iv.mpf(0)
    y0_pow = y0
    for m in range(1, M_deg + 1):
        bm = h0 * E1[m] - half * P[m]
        mac_int = mac_int + (bm / mp.iv.mpf(m)) * y0_pow
        y0_pow = y0_pow * y0

    # Rigorous Cauchy tail bound for int_0^{y0} sum_{m >= M_deg+1} b_m y^{m-1} dy
    M_ber = iv_bernoulli_kernel_circle_bound(r0_mac)
    M_B = abs(h0) * mp.iv.exp(two * r0_mac) + half * M_g_r0 * mp.iv.exp((half + a_par) * r0_mac) * M_ber
    q_rat = y0 / r0_mac
    assert iv_lt(q_rat, one), f"y0={y0} must be strictly < r0_mac={r0_mac}"
    tail_mac = (M_B / mp.iv.mpf(M_deg + 1)) * (q_rat ** (M_deg + 1)) / (one - q_rat)
    err_mac = mp.iv.mpf([-tail_mac.b, tail_mac.b])
    mac_part = mac_int + err_mac

    # Quadrature part on [y0, T]
    quad_sum = mp.iv.mpf(0)
    for y, w, g_y in zip(yq, wq, h_even_yq):
        t1 = h0 * mp.iv.exp(-two * y) / y
        t2 = g_y * mp.iv.exp(-(half + a_par) * y) / (-mp.iv.expm1(-two * y))
        quad_sum = quad_sum + w * (t1 - t2)
    err_q = mp.iv.mpf([-quad_err_bound.b, quad_err_bound.b])
    quad_part = quad_sum + err_q

    tail_inf = h0 * iv_gammainc_0(two * T_max)
    return mac_part + quad_part + tail_inf


# =============================================================================
# 5. RIGOROUS COMPLEX HERMITIAN LDL* CERTIFICATION AND EIGENVALUE BOUNDS
# =============================================================================


def iv_hermitian_ldl_certify(M_iv: List[List[IvComplex]]) -> Dict[str, Any]:
    """
    Rigorous complex Hermitian L D L* factorization in mp.iv.
    Verifies Hermiticity residuals M_{ij} - conj(M_{ji}) enclose 0, intersects
    each pair M_{ij} cap conj(M_{ji}) to build an exact Hermitian enclosure H,
    runs exact interval LDL* factorization, certifies inf(D_{ii}) > 0 for all
    pivots (proving kappa_- = 0 / strict positive-definiteness), and verifies
    reconstruction residual L D L* - H encloses 0.
    """
    n = len(M_iv)
    assert n >= 1 and all(len(row) == n for row in M_iv), "Matrix must be square"

    # 1. Verify Hermiticity and construct exact Hermitian enclosure H
    max_herm_res_ub = mp.mpf(0)
    H: List[List[IvComplex]] = [[mp.iv.mpc(0, 0) for _ in range(n)] for _ in range(n)]
    for i in range(n):
        mii = iv_to_c(M_iv[i][i])
        assert iv_contains_zero(mii.imag), f"Diagonal M[{i},{i}] imag does not enclose 0: {mii.imag}"
        diag_res = iv_abs(mii - iv_conj(mii)).b
        if diag_res > max_herm_res_ub:
            max_herm_res_ub = diag_res
        H[i][i] = mp.iv.mpc(mii.real, mp.iv.mpf(0))
        for j in range(i + 1, n):
            mij = iv_to_c(M_iv[i][j])
            mji = iv_to_c(M_iv[j][i])
            diff = mij - iv_conj(mji)
            assert iv_contains_zero(diff.real) and iv_contains_zero(diff.imag), (
                f"Hermiticity residual at ({i},{j}) does not enclose 0: {diff}"
            )
            res_ub = iv_abs(diff).b
            if res_ub > max_herm_res_ub:
                max_herm_res_ub = res_ub
            hij = iv_c_intersect(mij, iv_conj(mji))
            H[i][j] = hij
            H[j][i] = iv_conj(hij)

    # 2. Interval LDL* factorization
    L: List[List[IvComplex]] = [
        [mp.iv.mpc(1 if i == j else 0, 0) for j in range(n)] for i in range(n)
    ]
    D: List[IvReal] = [mp.iv.mpf(0)] * n

    certified_spd = True
    failed_index: Optional[int] = None
    for j in range(n):
        dj = H[j][j].real
        for k in range(j):
            dj = dj - iv_abs_sq(L[j][k]) * D[k]
        D[j] = dj
        if not iv_pos(dj):
            certified_spd = False
            failed_index = j
            break
        for i in range(j + 1, n):
            s = H[i][j]
            for k in range(j):
                s = s - L[i][k] * iv_conj(L[j][k]) * D[k]
            L[i][j] = iv_cdiv_real(s, dj)

    # 3. Verify L D L* - H encloses 0 when SPD succeeded
    max_recon_res_ub = mp.mpf(0)
    recon_encloses_zero = False
    if certified_spd:
        recon_encloses_zero = True
        for i in range(n):
            for j in range(i, n):
                val = mp.iv.mpc(0, 0)
                for k in range(min(i, j) + 1):
                    val = val + L[i][k] * iv_conj(L[j][k]) * D[k]
                res = val - H[i][j]
                if not (iv_contains_zero(res.real) and iv_contains_zero(res.imag)):
                    recon_encloses_zero = False
                ub = iv_abs(res).b
                if ub > max_recon_res_ub:
                    max_recon_res_ub = ub

    pivots_formatted = [format_enclosure(d, sig_digits=54) if iv_is_finite(d) else None for d in D]
    min_pivot_lo = min(d.a for d in D) if certified_spd else mp.mpf("-inf")

    return {
        "dimension": n,
        "certified_spd": bool(certified_spd and recon_encloses_zero),
        "failed_index": failed_index,
        "pivots_iv": D,
        "L_iv": L,
        "H_iv": H,
        "pivots": pivots_formatted,
        "min_pivot": format_enclosure(
            iv_from_endpoints(min(d.a for d in D), min(d.b for d in D)), sig_digits=54
        )
        if certified_spd
        else None,
        "min_pivot_lo_float": float(min_pivot_lo) if certified_spd else None,
        "hermiticity_encloses_zero": True,
        "hermiticity_residual_max": float(max_herm_res_ub),
        "reconstruction_encloses_zero": recon_encloses_zero,
        "reconstruction_residual_max": float(max_recon_res_ub),
    }


def _iv_shift_identity(H: List[List[IvComplex]], mu: IvReal, sign: int) -> List[List[IvComplex]]:
    """Return sign * (H - mu * I), i.e. H - mu*I (sign=+1) or mu*I - H (sign=-1)."""
    n = len(H)
    out = [[mp.iv.mpc(0, 0) for _ in range(n)] for _ in range(n)]
    for i in range(n):
        for j in range(n):
            val = H[i][j] - mp.iv.mpc(mu, mp.iv.mpf(0)) if i == j else H[i][j]
            out[i][j] = val if sign > 0 else -val
    return out


def _rayleigh_quotient_iv(H: List[List[IvComplex]], v_mp: mp.matrix) -> IvReal:
    """Rigorous enclosure of (v^* H v) / (v^* v) for non-zero oracle vector v_mp."""
    n = len(H)
    v_iv = [mp.iv.mpc(iv_point(mp.re(v_mp[i])), iv_point(mp.im(v_mp[i]))) for i in range(n)]
    num = mp.iv.mpf(0)
    den = mp.iv.mpf(0)
    for i in range(n):
        den = den + iv_abs_sq(v_iv[i])
        num = num + iv_abs_sq(v_iv[i]) * H[i][i].real
        for j in range(i + 1, n):
            cross = iv_conj(v_iv[i]) * H[i][j] * v_iv[j]
            num = num + mp.iv.mpf(2) * cross.real
    return num / den


def iv_certify_eigs_and_cond(ldl_cert: Dict[str, Any]) -> Dict[str, Any]:
    """
    Certify rigorous >50-digit enclosures for lambda_min(G), lambda_max(G), and
    an exact certified upper bound on cond(G) = lambda_max / lambda_min using:
      - Rayleigh quotient upper bound on lambda_min and lower bound on lambda_max,
      - LDL* positive-definiteness certification of (H - mu * I) and (nu * I - H).
    """
    assert ldl_cert["certified_spd"], "Matrix must first be LDL*-certified SPD"
    H: List[List[IvComplex]] = ldl_cert["H_iv"]
    n = ldl_cert["dimension"]

    with mp.workdps(MP_ORACLE_DPS):
        H_mp = mp.matrix(
            [[mp.mpc(mp.mpf(H[i][j].real.mid), mp.mpf(H[i][j].imag.mid)) for j in range(n)] for i in range(n)]
        )
        H_mp = mp.mpf("0.5") * (H_mp + H_mp.H)
        evals, Q = mp.eighe(H_mp)
        order = sorted(range(n), key=lambda k: mp.re(evals[k]))
        idx_min, idx_max = order[0], order[-1]
        lmin_est = mp.re(evals[idx_min])
        lmax_est = mp.re(evals[idx_max])
        v_min = mp.matrix([Q[r, idx_min] for r in range(n)])
        v_max = mp.matrix([Q[r, idx_max] for r in range(n)])

    rq_min = _rayleigh_quotient_iv(H, v_min)
    rq_max = _rayleigh_quotient_iv(H, v_max)

    # Certify lambda_min > mu via LDL* on (H - mu * I)
    mu_cert = None
    delta = mp.mpf("1e-52")
    for _ in range(20):
        mu_pt = lmin_est * (mp.mpf(1) - delta)
        if mu_pt <= 0:
            break
        mu_iv = iv_point(mu_pt)
        res_mu = iv_hermitian_ldl_certify(_iv_shift_identity(H, mu_iv, +1))
        if res_mu["certified_spd"]:
            mu_cert = mu_pt
            break
        delta *= 100
    assert mu_cert is not None, "Failed to certify lower bound on lambda_min via shifted LDL*"

    # Certify lambda_max < nu via LDL* on (nu * I - H)
    nu_cert = None
    delta = mp.mpf("1e-54")
    for _ in range(20):
        nu_pt = lmax_est * (mp.mpf(1) + delta)
        nu_iv = iv_point(nu_pt)
        res_nu = iv_hermitian_ldl_certify(_iv_shift_identity(H, nu_iv, -1))
        if res_nu["certified_spd"]:
            nu_cert = nu_pt
            break
        delta *= 100
    assert nu_cert is not None, "Failed to certify upper bound on lambda_max via shifted LDL*"

    lmin_iv = iv_from_endpoints(mu_cert, rq_min.b) + mp.iv.mpf(0)
    lmax_iv = iv_from_endpoints(rq_max.a, nu_cert) + mp.iv.mpf(0)
    cond_iv = lmax_iv / lmin_iv

    return {
        "lambda_min": format_enclosure(lmin_iv, sig_digits=52),
        "lambda_max": format_enclosure(lmax_iv, sig_digits=52),
        "cond": format_enclosure(cond_iv, sig_digits=52),
        "lambda_min_iv": lmin_iv,
        "lambda_max_iv": lmax_iv,
        "cond_iv": cond_iv,
    }
