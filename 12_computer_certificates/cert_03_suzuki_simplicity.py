#!/usr/bin/env python3
"""
Certificate C3: Suzuki Screw-Function Positivity and Finite Arithmetic Simplicity Windows
=========================================================================================

Self-contained 65-digit interval-arithmetic certificate (`mp.iv.dps = 65`,
guaranteeing >50 decimal digits of precision in every certified enclosure) for:
  1. Suzuki screw-function Hermiticity Psi_chi(-t) = conj(Psi_chi(t)) and
     positive-semidefiniteness / strict LDL^* positivity of the screw-increment
     Gram matrix G_screw(u_j, u_k) = Psi_chi(u_j) + conj(Psi_chi(u_k)) - Psi_chi(u_j - u_k)
     on sample grids in [-2.5, 2.5] for `zeta`, `chi_m4`, and `chi_5_1`.
  2. Rigorous interval Taylor moments S_k(chi; 0) (k = 1, 2, 3) via Euler-Maclaurin
     Hurwitz zeta and shifted Stirling LogGamma Taylor jets (degree 8), paired against
     prime-only compressed inverse-differentiation trace powers Tr(B_{chi, tau}^{2k})
     at tau = 2.5 (p^r <= 148) via interval Cholesky, Rump/Ostrowski orthogonal
     similarity, and interval Gershgorin / trace-power enclosures.
  3. Certified simplicity defect intervals D_{tau, k} = S_k - Tr(B^{2k}) with inf D_{tau, k} > 0
     and simplicity windows [-W_cert, W_cert] with inf W_cert > gamma_1(chi),
     rigorously certifying m_chi(gamma) = 1 on [-W_cert, W_cert] (plus purely
     prime-only codimension-1 compression B_sub without Taylor input).

Anti-circularity: All screw matrices, Gram matrices G_{tau}, and compressed inverse
matrices M_{tau} (except the single rank-1 entry M_{0,0} for complex chi_5_1,
which uses c_0 = xi'(0)/xi(0), and completely zero Taylor data in B_sub) are
assembled purely from prime powers p^r <= exp(2*tau), chi(p^r), and Gamma'/Gamma.
"""

from __future__ import annotations

import json
import math
import sys
import time
from fractions import Fraction
from pathlib import Path
from typing import Any, Callable, Dict, List, Sequence, Tuple

import mpmath as mp
import numpy as np

ROOT_DIR = Path(__file__).resolve().parent.parent
SHARED_DIR = ROOT_DIR / "00_shared_spec"
if str(SHARED_DIR) not in sys.path:
    sys.path.insert(0, str(SHARED_DIR))

from conventions import CHARACTERS, von_mangoldt_table  # noqa: E402

OUT_DIR = Path(__file__).resolve().parent
TARGET_DPS = 65
WORK_DPS = 85

# Exact rational Bernoulli numbers up to B_{84}
def _bernoulli_rationals(max_m: int = 42) -> List[Fraction]:
    B = [Fraction(0)] * (2 * max_m + 1)
    B[0] = Fraction(1)
    B[1] = Fraction(-1, 2)
    for m in range(2, 2 * max_m + 1, 2):
        s = Fraction(0)
        comb = Fraction(1)
        for j in range(m):
            s += comb * B[j]
            comb = comb * (m + 1 - j) // (j + 1)
        B[m] = -s / (m + 1)
    return B


_B_RAT = _bernoulli_rationals(42)


# ---------------------------------------------------------------------------
# Self-contained mp.iv helpers (65+ decimal digits)
# ---------------------------------------------------------------------------

def iv_mpf_from_frac(f: Fraction) -> Any:
    return mp.iv.mpf(f.numerator) / mp.iv.mpf(f.denominator)


def iv_midpoint_mpf(iv_val: Any) -> Any:
    """Midpoint at active mp.iv.dps without truncating to mp.mp.dps."""
    return (mp.iv.mpf(iv_val.a) + mp.iv.mpf(iv_val.b)) / 2


def iv_lo_str(x: Any, digits: int = 60) -> str:
    with mp.workdps(TARGET_DPS + 10):
        return mp.nstr(mp.make_mpf(x._mpi_[0]), digits)


def iv_hi_str(x: Any, digits: int = 60) -> str:
    with mp.workdps(TARGET_DPS + 10):
        return mp.nstr(mp.make_mpf(x._mpi_[1]), digits)


def iv_lo_float(x: Any) -> float:
    return float(mp.make_mpf(x._mpi_[0]))


def iv_hi_float(x: Any) -> float:
    return float(mp.make_mpf(x._mpi_[1]))


def iv_conj(z: Any) -> Any:
    """Complex conjugate for ivmpc / ivmpf (avoids mpmath 1.3 ivmpc.conjugate bug)."""
    return mp.iv.mpc(z.real, -z.imag) if hasattr(z, "imag") else z


def iv_sinh(x: Any) -> Any:
    ex = mp.iv.exp(x)
    return (ex - 1 / ex) / 2


def iv_cosh(x: Any) -> Any:
    ex = mp.iv.exp(x)
    return (ex + 1 / ex) / 2


def iv_chi_val(cname: str, n: int) -> Any:
    """Exact algebraic Dirichlet character value in mp.iv."""
    if cname == "zeta":
        return mp.iv.mpc(1)
    if cname == "chi_m4":
        r = n % 4
        if r % 2 == 0:
            return mp.iv.mpc(0)
        return mp.iv.mpc(1 if r == 1 else -1)
    if cname == "chi_5_1":
        r = n % 5
        return {
            0: mp.iv.mpc(0),
            1: mp.iv.mpc(1),
            2: mp.iv.mpc(0, 1),
            3: mp.iv.mpc(0, -1),
            4: mp.iv.mpc(-1),
        }[r]
    raise ValueError(f"Unsupported character {cname}")


def iv_euler_gamma() -> Any:
    """Rigorous interval enclosure of Euler's constant via Euler-Maclaurin."""
    old = mp.iv.dps
    mp.iv.dps = WORK_DPS
    try:
        N = 80
        s = sum(mp.iv.mpf(1) / k for k in range(1, N)) + mp.iv.mpf(1) / (2 * N) - mp.iv.log(mp.iv.mpf(N))
        for m in range(1, 36):
            s += iv_mpf_from_frac(_B_RAT[2 * m]) / (2 * m * (mp.iv.mpf(N) ** (2 * m)))
        m_next = 36
        rem = abs(iv_mpf_from_frac(_B_RAT[2 * m_next])) / (2 * m_next * (mp.iv.mpf(N) ** (2 * m_next)))
        s += mp.iv.mpf([-rem.b, rem.b])
    finally:
        mp.iv.dps = old
    return +s


_EULER_GAMMA_CACHE: Any = None


def get_iv_euler_gamma() -> Any:
    global _EULER_GAMMA_CACHE
    if _EULER_GAMMA_CACHE is None:
        _EULER_GAMMA_CACHE = iv_euler_gamma()
    return _EULER_GAMMA_CACHE


def iv_gammainc_0(A: Any) -> Any:
    """Rigorous interval enclosure of Gamma(0, A) = E_1(A) for 0 < A <= 25."""
    old = mp.iv.dps
    mp.iv.dps = WORK_DPS
    try:
        A_w = mp.iv.mpf(A)
        eg = iv_euler_gamma()
        K = max(85, int(math.ceil(float(A_w.b) * 4.5 + 85)))
        total = -eg - mp.iv.log(A_w)
        term = mp.iv.mpf(1)
        for k in range(1, K + 1):
            term = -term * A_w / k
            total -= term / k
        next_abs = abs(term * A_w / (K + 1)) / (K + 1)
        ratio = A_w / (K + 2)
        assert ratio.b < 1
        rem_b = (next_abs / (1 - ratio)).b
        total += mp.iv.mpf([-rem_b, rem_b])
    finally:
        mp.iv.dps = old
    return +total


def iv_leggauss(n: int) -> Tuple[List[Any], List[Any]]:
    """
    Compute n-point Gauss-Legendre nodes and weights on [-1, 1] rigorously
    certified via interval Newton steps on P_n(x) = 0 at high working precision.
    """
    newton_dps = max(WORK_DPS + 25, 110)
    with mp.workdps(newton_dps):
        x0, _ = np.polynomial.legendre.leggauss(n)
        roots_mp = []
        for k in range(n):
            x = mp.mpf(float(x0[k]))
            for _ in range(10):
                p0, p1 = mp.mpf(1), x
                for j in range(2, n + 1):
                    p0, p1 = p1, ((2 * j - 1) * x * p1 - (j - 1) * p0) / j
                dp = n * (x * p1 - p0) / (x * x - 1)
                x -= p1 / dp
            roots_mp.append(x)
        roots_mp.sort()
        root_strs = [mp.nstr(x, newton_dps - 2) for x in roots_mp]

    old = mp.iv.dps
    mp.iv.dps = newton_dps
    try:
        xs_raw: List[Any] = []
        ws_raw: List[Any] = []
        rad = mp.iv.mpf("1e-70")

        def eval_pn_dpn(xv: Any) -> Tuple[Any, Any]:
            p0, p1 = mp.iv.mpf(1), xv
            for j in range(2, n + 1):
                p0, p1 = p1, ((2 * j - 1) * xv * p1 - (j - 1) * p0) / j
            dp = n * (xv * p1 - p0) / (xv * xv - 1)
            return p1, dp

        for rs in root_strs:
            xm = mp.iv.mpf(rs)
            xb = xm + mp.iv.mpf([-rad, rad])
            pm, _ = eval_pn_dpn(xm)
            _, dpb = eval_pn_dpn(xb)
            x1 = xm - pm / dpb
            assert x1 in xb, f"Interval Newton failed to contract GL root {rs}"
            xm2 = iv_midpoint_mpf(x1)
            pm2, _ = eval_pn_dpn(xm2)
            _, dpx1 = eval_pn_dpn(x1)
            x2 = xm2 - pm2 / dpx1
            lo = max(x1.a, x2.a)
            hi = min(x1.b, x2.b)
            assert lo <= hi, f"Disjoint Newton iterates for GL root {rs}"
            x_fin = mp.iv.mpf([lo, hi])
            _, dpx2 = eval_pn_dpn(x_fin)
            w_fin = 2 / ((1 - x_fin * x_fin) * dpx2 * dpx2)
            xs_raw.append(x_fin)
            ws_raw.append(w_fin)
    finally:
        mp.iv.dps = old

    old2 = mp.iv.dps
    mp.iv.dps = WORK_DPS
    try:
        xs_iv = [+x for x in xs_raw]
        ws_iv = [+w for w in ws_raw]
    finally:
        mp.iv.dps = old2
    return xs_iv, ws_iv


def iv_quad_bernstein_err(
    fn_complex: Callable[[Any], Any],
    a_iv: Any,
    b_iv: Any,
    xs_iv: Sequence[Any],
    ws_iv: Sequence[Any],
    rho_val: float,
    n_arc: int = 16,
) -> Tuple[Any, Any]:
    """
    Evaluate int_a^b f(y) dy rigorously using Gauss-Legendre nodes xs_iv, ws_iv
    at WORK_DPS plus Bernstein-ellipse E_rho Cauchy truncation bound.
    Returns (integral_iv, error_bound_mpf).
    """
    n = len(xs_iv)
    old = mp.iv.dps
    mp.iv.dps = WORK_DPS
    try:
        a = mp.iv.mpf(a_iv)
        b = mp.iv.mpf(b_iv)
        mid = (a + b) / 2
        half = (b - a) / 2

        qsum = mp.iv.mpc(0)
        for xj, wj in zip(xs_iv, ws_iv):
            qsum += wj * fn_complex(mid + half * xj)
        qval = half * qsum

        # Bound M_rho = sup_{z in E_rho} |f(mid + half * z)| by covering theta in [0, 2*pi]
        rho = mp.iv.mpf(str(rho_val))
        inv_rho = 1 / rho
        r_plus = (rho + inv_rho) / 2
        r_minus = (rho - inv_rho) / 2
        dtheta = 2 * mp.iv.pi / n_arc
        M_bound = mp.iv.mpf(0)
        for k in range(n_arc):
            th = mp.iv.mpf([k, k + 1]) * dtheta
            u_re = r_plus * mp.iv.cos(th)
            u_im = r_minus * mp.iv.sin(th)
            z_arc = mid + half * mp.iv.mpc(u_re, u_im)
            val_arc = fn_complex(z_arc)
            mag = abs(val_arc).b
            if mag > M_bound.b:
                M_bound = mp.iv.mpf(mag)

        # Tail bound for k >= 2n: 4*M / rho^{2n} * rho/(rho-1) * (1 + 1/(4n^2 - 1))
        tail_err = (
            4 * M_bound / (rho ** (2 * n))
            * (rho / (rho - 1))
            * (1 + mp.iv.mpf(1) / (4 * n * n - 1))
        )
        # Account for finite interval precision of GL nodes/weights (negligible < 1e-70 at WORK_DPS=85)
        w_err = abs(sum(ws_iv) - 2)
        node_err = 2 * n * max(float(x.delta) for x in xs_iv)
        total_err = half * (tail_err + M_bound * (w_err + mp.iv.mpf(str(node_err))))
        eb = total_err.b
        qval += mp.iv.mpc(mp.iv.mpf([-eb, eb]), mp.iv.mpf([-eb, eb]))
    finally:
        mp.iv.dps = old
    return +qval, mp.iv.mpf(eb)


# ---------------------------------------------------------------------------
# Taylor-Jet Interval Arithmetic (Degree D) for S_k(chi; z0) and Arch [0, y0]
# ---------------------------------------------------------------------------

def j_const(c: Any, D: int, is_complex: bool = True) -> List[Any]:
    z = mp.iv.mpc(0) if is_complex else mp.iv.mpf(0)
    return [c] + [z] * D


def j_add(a: Sequence[Any], b: Sequence[Any]) -> List[Any]:
    return [x + y for x, y in zip(a, b)]


def j_sub(a: Sequence[Any], b: Sequence[Any]) -> List[Any]:
    return [x - y for x, y in zip(a, b)]


def j_mul(a: Sequence[Any], b: Sequence[Any]) -> List[Any]:
    D = len(a) - 1
    z = a[0] * 0
    res = [z] * (D + 1)
    for i in range(D + 1):
        ai = a[i]
        for j in range(D + 1 - i):
            res[i + j] += ai * b[j]
    return res


def j_div(a: Sequence[Any], b: Sequence[Any]) -> List[Any]:
    D = len(a) - 1
    b0 = b[0]
    res = [a[0] * 0] * (D + 1)
    for k in range(D + 1):
        s = a[k]
        for j in range(1, k + 1):
            s -= b[j] * res[k - j]
        res[k] = s / b0
    return res


def j_exp(a: Sequence[Any]) -> List[Any]:
    D = len(a) - 1
    c0 = mp.iv.exp(a[0])
    res = [c0] + [c0 * 0] * D
    for k in range(1, D + 1):
        s = c0 * 0
        for j in range(1, k + 1):
            s += j * a[j] * res[k - j]
        res[k] = s / k
    return res


def j_log(a: Sequence[Any]) -> List[Any]:
    D = len(a) - 1
    a0 = a[0]
    res = [mp.iv.log(a0)] + [a0 * 0] * D
    for k in range(1, D + 1):
        s = k * a[k]
        for j in range(1, k):
            s -= j * res[j] * a[k - j]
        res[k] = s / (k * a0)
    return res


def iv_loggamma_jet(z_jet: Sequence[Any]) -> List[Any]:
    """
    Rigorous interval Taylor jet of log(Gamma(z)) using argument shift Z = z + 40
    and Stirling's asymptotic series with exact error bound.
    """
    D = len(z_jet) - 1
    K_shift = 40
    M_st = 28
    # Z = z + K_shift
    Z = list(z_jet)
    Z[0] = Z[0] + K_shift

    logZ = j_log(Z)
    half_c = j_const(mp.iv.mpc("0.5"), D)
    Z_minus_half = j_sub(Z, half_c)
    half_log2pi = mp.iv.mpf("0.5") * mp.iv.log(2 * mp.iv.pi)
    res = j_sub(j_mul(Z_minus_half, logZ), Z)
    res[0] += half_log2pi

    # Add sum_{k=1}^{M_st} B_{2k} / (2k*(2k-1)) * Z^{-(2k-1)}
    invZ = j_div(j_const(mp.iv.mpc(1), D), Z)
    invZ2 = j_mul(invZ, invZ)
    cur_pow = list(invZ)
    for k in range(1, M_st + 1):
        coeff = iv_mpf_from_frac(_B_RAT[2 * k]) / (2 * k * (2 * k - 1))
        for d in range(D + 1):
            res[d] += coeff * cur_pow[d]
        if k < M_st:
            cur_pow = j_mul(cur_pow, invZ2)

    # Stirling remainder bound on disk |w| <= r_w = 0.5 around Re(Z_0) >= 40
    r_w = mp.iv.mpf("0.5")
    Z0_min = abs(Z[0]).a - r_w
    b_next = abs(iv_mpf_from_frac(_B_RAT[2 * (M_st + 1)]))
    # sec(arg(Z)/2) <= sqrt(2) safely for Re(Z) >= 39
    sec_bound = mp.iv.mpf("1.05")
    st_err = (
        b_next / ((2 * M_st + 2) * (2 * M_st + 1) * (Z0_min ** (2 * M_st + 1)))
        * (sec_bound ** (2 * M_st + 1))
    )
    for d in range(D + 1):
        eb = (st_err / (r_w ** d)).b
        res[d] += mp.iv.mpc(mp.iv.mpf([-eb, eb]), mp.iv.mpf([-eb, eb]))

    # Subtract sum_{j=0}^{K_shift-1} log(z + j)
    for j in range(K_shift):
        zj = list(z_jet)
        zj[0] = zj[0] + j
        res = j_sub(res, j_log(zj))
    return res


def iv_hurwitz_zeta_jet(s_jet: Sequence[Any], a_iv: Any, N: int = 150, M: int = 38) -> List[Any]:
    """
    Rigorous interval Taylor jet of Hurwitz zeta(s, a) with respect to w around s(0)
    via Euler-Maclaurin + Cauchy remainder bound on disk |w| <= 0.5.
    """
    D = len(s_jet) - 1
    a = mp.iv.mpf(a_iv)
    one_j = j_const(mp.iv.mpc(1), D)
    total = j_const(mp.iv.mpc(0), D)

    # -s_jet
    neg_s = [-x for x in s_jet]
    for n in range(N):
        log_na = mp.iv.log(n + a)
        arg = [log_na * x for x in neg_s]
        total = j_add(total, j_exp(arg))

    Na = N + a
    logNa = mp.iv.log(Na)
    Na_ms = j_exp([logNa * x for x in neg_s])
    s_m1 = list(s_jet)
    s_m1[0] -= 1
    total = j_add(total, j_div([Na * x for x in Na_ms], s_m1))
    total = j_add(total, [mp.iv.mpf("0.5") * x for x in Na_ms])

    poch = list(s_jet)
    inv_Na2 = 1 / (Na * Na)
    term_pow = [x / Na for x in Na_ms]
    for k in range(1, M + 1):
        cf = iv_mpf_from_frac(_B_RAT[2 * k]) / mp.iv.mpf(math.factorial(2 * k))
        contrib = j_mul(poch, term_pow)
        for d in range(D + 1):
            total[d] += cf * contrib[d]
        if k < M:
            s_a = list(s_jet)
            s_a[0] += 2 * k - 1
            s_b = list(s_jet)
            s_b[0] += 2 * k
            poch = j_mul(poch, j_mul(s_a, s_b))
            term_pow = [x * inv_Na2 for x in term_pow]

    # Remainder bound uniformly on disk |w| <= r_w = 0.5
    r_w = mp.iv.mpf("0.5")
    s_disk = s_jet[0] + mp.iv.mpc(mp.iv.mpf([-r_w, r_w]), mp.iv.mpf([-r_w, r_w]))
    poch_2M_mag = mp.iv.mpf(1)
    for j in range(2 * M):
        poch_2M_mag *= abs(s_disk + j)
    sig_min = s_disk.real.a
    b2m = abs(iv_mpf_from_frac(_B_RAT[2 * M]))
    fact2M = mp.iv.mpf(math.factorial(2 * M))
    rem_disk = (
        (b2m / fact2M)
        * poch_2M_mag
        / (sig_min + 2 * M - 1)
        * mp.iv.exp((1 - sig_min - 2 * M) * logNa)
    )
    for d in range(D + 1):
        eb = (rem_disk / (r_w ** d)).b
        total[d] += mp.iv.mpc(mp.iv.mpf([-eb, eb]), mp.iv.mpf([-eb, eb]))
    return total


def iv_csqrt(z: Any) -> Any:
    """Complex square root in mp.iv for Re(z) + |z| > 0."""
    r = abs(z)
    rx = r + z.real
    assert rx.a > 0, "Complex sqrt branch cut encountered"
    re_part = mp.iv.sqrt(rx / 2)
    im_part = z.imag / mp.iv.sqrt(2 * rx)
    return mp.iv.mpc(re_part, im_part)


def iv_eps_inv_sqrt(cname: str) -> Any:
    """Compute epsilon(chi)^(-1/2) rigorously in mp.iv (with canonical branch sign)."""
    spec = CHARACTERS[cname]
    if spec.q == 1:
        return mp.iv.mpc(1)
    q = spec.q
    tau = mp.iv.mpc(0)
    for r in range(1, q):
        c = iv_chi_val(cname, r)
        if c != 0:
            ang = 2 * mp.iv.pi * r / q
            tau += c * mp.iv.mpc(mp.iv.cos(ang), mp.iv.sin(ang))
    ia = mp.iv.mpc(0, 1) if spec.a == 1 else mp.iv.mpc(1)
    eps = tau / (ia * mp.iv.sqrt(mp.iv.mpf(q)))
    u = 1 / iv_csqrt(eps)
    # Verify canonical sign so xi_chi(0) > 0
    # Evaluate Lambda(1/2, chi) directly
    s0 = mp.iv.mpf("0.5")
    L0 = mp.iv.mpc(0)
    for r in range(1, q):
        c = iv_chi_val(cname, r)
        if c != 0:
            z_jet = iv_hurwitz_zeta_jet([mp.iv.mpc(s0)], mp.iv.mpf(r) / q, N=120, M=32)
            L0 += c * z_jet[0]
    L0 *= mp.iv.exp(-s0 * mp.iv.log(mp.iv.mpf(q)))
    g0 = mp.iv.gamma((s0 + spec.a) / 2)
    qp0 = mp.iv.exp(((s0 + spec.a) / 2) * mp.iv.log(mp.iv.mpf(q) / mp.iv.pi))
    val0 = u * qp0 * g0 * L0
    if val0.real.b < 0:
        u = -u
    assert val0.real.a > 0 or (-val0).real.a > 0
    return u


def iv_xi_chi_jet(cname: str, z0_iv: Any, D: int = 8) -> List[Any]:
    """
    Rigorous degree-D Taylor jet of xi_chi(z0 + w) in mp.iv at WORK_DPS.
    """
    old = mp.iv.dps
    mp.iv.dps = WORK_DPS
    try:
        spec = CHARACTERS[cname]
        q = spec.q
        a = spec.a
        z0 = mp.iv.mpc(z0_iv)
        # s(w) = 1/2 + i*z0 + i*w
        s_jet = [mp.iv.mpc("0.5") + mp.iv.mpc(0, 1) * z0, mp.iv.mpc(0, 1)] + [mp.iv.mpc(0)] * (D - 1)
        if q == 1:
            z_half = [x / 2 for x in s_jet]
            lg = iv_loggamma_jet(z_half)
            log_pi = mp.iv.log(mp.iv.pi)
            fac_exp = j_exp(j_sub(lg, [log_pi * x for x in z_half]))
            s_m1 = list(s_jet)
            s_m1[0] -= 1
            poly = [mp.iv.mpf("0.5") * x for x in j_mul(s_jet, s_m1)]
            zeta_j = iv_hurwitz_zeta_jet(s_jet, mp.iv.mpf(1))
            xi_j = j_mul(j_mul(poly, fac_exp), zeta_j)
        else:
            u = iv_eps_inv_sqrt(cname)
            sa_half = list(s_jet)
            sa_half[0] += a
            sa_half = [x / 2 for x in sa_half]
            lg = iv_loggamma_jet(sa_half)
            log_qp = mp.iv.log(mp.iv.mpf(q) / mp.iv.pi)
            fac_exp = j_exp(j_add(lg, [log_qp * x for x in sa_half]))
            L_j = j_const(mp.iv.mpc(0), D)
            for r in range(1, q):
                c = iv_chi_val(cname, r)
                if c != 0:
                    hz = iv_hurwitz_zeta_jet(s_jet, mp.iv.mpf(r) / q)
                    L_j = j_add(L_j, [c * x for x in hz])
            q_ms = j_exp([-mp.iv.log(mp.iv.mpf(q)) * x for x in s_jet])
            L_j = j_mul(L_j, q_ms)
            xi_j = [u * x for x in j_mul(fac_exp, L_j)]
    finally:
        mp.iv.dps = old
    return [+x for x in xi_j]


def iv_taylor_moments(cname: str, z0_str: str = "0") -> Dict[str, Any]:
    """
    Certify S_k(chi; z0) = -2k * [w^{2k}] log(xi_chi(z0 + w) / xi_chi(z0))
    for k = 1, 2, 3 and c0 = xi'(z0)/xi(z0) in mp.iv (dps=65).
    """
    D = 8
    xi_j = iv_xi_chi_jet(cname, mp.iv.mpf(z0_str), D=D)
    xi0 = xi_j[0].real
    assert xi0.a > 0 or xi0.b < 0
    p = [c / xi_j[0] for c in xi_j]
    a_log = [mp.iv.mpc(0)] * (D + 1)
    for m in range(1, D + 1):
        s = m * p[m]
        for j in range(1, m):
            s -= j * a_log[j] * p[m - j]
        a_log[m] = s / m
    # Cross-check with j_log(p)
    a_dir = j_log(p)
    S_k: Dict[int, Any] = {}
    for k in (1, 2, 3):
        sk1 = (-2 * k * a_log[2 * k]).real
        sk2 = (-2 * k * a_dir[2 * k]).real
        assert 0 in (sk1 - sk2)
        S_k[k] = sk1
    return {
        "xi_z0": xi0,
        "c0_log_deriv": a_log[1].real,
        "S_k": S_k,
    }


def iv_enclose_lowest_zero(cname: str, seed_float: float) -> Any:
    """Enclose a simple real zero of xi_chi(x) = 0 rigorously by interval Newton."""
    old = mp.iv.dps
    mp.iv.dps = WORK_DPS
    try:
        # Polish seed in mp.mp
        with mp.workdps(WORK_DPS):
            from conventions import xi_chi_mp
            spec = CHARACTERS[cname]
            r_mp = mp.findroot(lambda t: mp.re(xi_chi_mp(spec, t)), mp.mpf(str(seed_float)), solver="secant", tol=mp.mpf("1e-72"))
            r_str = mp.nstr(mp.re(r_mp), WORK_DPS - 3)
        xm = mp.iv.mpf(r_str)
        rad = mp.iv.mpf("1e-55")
        xb = xm + mp.iv.mpf([-rad, rad])
        val_m = iv_xi_chi_jet(cname, xm, D=1)[0].real
        der_b = iv_xi_chi_jet(cname, xb, D=1)[1].real
        x_new = xm - val_m / der_b
        assert x_new in xb, f"Interval Newton failed for {cname} zero near {seed_float}"
        # Check strict sign change at endpoints of x_new
        v_lo = iv_xi_chi_jet(cname, mp.iv.mpf(x_new.a), D=1)[0].real
        v_hi = iv_xi_chi_jet(cname, mp.iv.mpf(x_new.b), D=1)[0].real
        assert (v_lo.b < 0 and v_hi.a > 0) or (v_lo.a > 0 and v_hi.b < 0)
    finally:
        mp.iv.dps = old
    return +x_new


# ---------------------------------------------------------------------------
# Part 1: Suzuki Screw Function Psi_chi(t) & Screw Gram Positivity
# ---------------------------------------------------------------------------

def _arch_screw_small_taylor(a_par: int, t_iv: Any, y0_iv: Any, D: int = 68) -> Any:
    """
    Rigorous Taylor integration on [0, y0] of:
      g(y) = (t/2) * (e^{-2y} - 1)/y + (1/(2y)) * (t - 2*(t - y)*e^{-(1/2+a)*y} * (y/(1-e^{-2y})))
    Wait: simplify directly!
      (t/2)*e^{-2y}/y - (t-y)*e^{-(1/2+a)y}/(1-e^{-2y})
      = (t/2)*(e^{-2y}-1)/y + (t/2)*(1 - (2y/(1-e^{-2y}))*e^{-(1/2+a)y})/y
        + (1/2) * (2y/(1-e^{-2y})) * e^{-(1/2+a)y}.
    Valid for |y| <= y0 < pi!
    """
    # Compute power series up to degree D in y:
    # A(y) = (e^{-2y} - 1)/y = sum_{k=0}^D (-2)^{k+1}/(k+1)! * y^k
    # B(y) = 2y / (1 - e^{-2y}) = sum_{k=0}^D (-1)^k B_k (-2)^k / k! * y^k
    #      = 1 + y + sum_{m=1}^{D//2} B_{2m} * 2^{2m} / (2m)! * y^{2m}
    B_ser = [mp.iv.mpf(0)] * (D + 2)
    B_ser[0] = mp.iv.mpf(1)
    B_ser[1] = mp.iv.mpf(1)
    for m in range(1, (D + 1) // 2 + 1):
        if 2 * m <= D + 1:
            B_ser[2 * m] = iv_mpf_from_frac(_B_RAT[2 * m]) * (mp.iv.mpf(2) ** (2 * m)) / mp.iv.mpf(math.factorial(2 * m))

    alpha = -(mp.iv.mpf("0.5") + a_par)
    E_ser = [mp.iv.mpf(0)] * (D + 2)
    E_ser[0] = mp.iv.mpf(1)
    for k in range(1, D + 2):
        E_ser[k] = E_ser[k - 1] * alpha / k

    BE_ser = j_mul(B_ser, E_ser)  # degree D+1; BE_ser[0] == 1

    # Integrand g(y) = sum_{k=0}^D c_k y^k
    total = mp.iv.mpf(0)
    y0_pow = y0_iv
    a_fact = mp.iv.mpf(1)
    for k in range(D + 1):
        # Term 1: (t/2) * (-2)^{k+1} / (k+1)!
        a_fact = a_fact * (-2) / (k + 1)
        c1 = (t_iv / 2) * a_fact
        # Term 2: -(t/2) * BE_ser[k+1]
        c2 = -(t_iv / 2) * BE_ser[k + 1]
        # Term 3: +(1/2) * BE_ser[k]
        c3 = mp.iv.mpf("0.5") * BE_ser[k]
        ck = c1 + c2 + c3
        total += ck * y0_pow / (k + 1)
        y0_pow *= y0_iv

    # Rigorous Cauchy remainder on disk |z| <= R_c = 2.2 (< pi = 3.14159):
    # For |z| = R_c = 2.2:
    # |g(z)| <= (t/2) * (e^{2*R_c} + 1)/R_c + (t + R_c)*e^{(0.5+a)*R_c}/|1 - e^{-2z}|
    # Since |e^{-2z}| >= e^{-2*R_c} or on |z|=2.2: min |1 - e^{-2z}| occurs at z = +-i*2.2 -> |1 - e^{-4.4i}| = 2|sin(2.2)| ~ 1.617,
    # or real z = +2.2 -> 1 - e^{-4.4} ~ 0.9877! More precisely, for w = 2z with |w| = 4.4:
    # Wait: |1 - e^{-w}| = |e^{-w/2}| * 2 |sinh(w/2)| >= e^{-R_c} * 2 * |sinh(Re z) cos(Im z) ...|?
    # Better: cover |z| = 2.2 with 24 interval arcs in mp.iv to bound |g(z)| rigorously!
    R_c = mp.iv.mpf("2.2")
    n_arc = 24
    dth = 2 * mp.iv.pi / n_arc
    M_c = mp.iv.mpf(0)
    for k in range(n_arc):
        th = mp.iv.mpf([k, k + 1]) * dth
        z = R_c * mp.iv.mpc(mp.iv.cos(th), mp.iv.sin(th))
        val = (t_iv / 2) * mp.iv.exp(-2 * z) / z - (t_iv - z) * mp.iv.exp(alpha * z) / (1 - mp.iv.exp(-2 * z))
        mag = abs(val).b
        if mag > M_c.b:
            M_c = mp.iv.mpf(mag)
    # Sum_{k >= D+1} |c_k| y0^{k+1}/(k+1) <= M_c * (y0/R_c)^{D+1} * y0 / ((D+2)*(1 - y0/R_c))
    q_r = y0_iv / R_c
    err = M_c * (q_r ** (D + 1)) * y0_iv / ((D + 2) * (1 - q_r))
    eb = err.b
    return total + mp.iv.mpf([-eb, eb])


def iv_suzuki_screw(
    cname: str,
    t_iv: Any,
    xs_gl: Sequence[Any],
    ws_gl: Sequence[Any],
    vm_full: Sequence[Tuple[int, int]],
) -> Any:
    """
    Evaluate Suzuki's screw function Psi_chi(t) purely from prime powers p^r <= exp(|t|)
    and Gamma'/Gamma in mp.iv (dps=65), using direct ramp test function r_t for t > 0
    and r_t = r_{|t|}^* for t < 0.
    """
    old = mp.iv.dps
    mp.iv.dps = WORK_DPS
    try:
        spec = CHARACTERS[cname]
        q = spec.q
        a = spec.a
        t = mp.iv.mpf(t_iv)
        if t == 0:
            return mp.iv.mpc(0)
        is_neg = t.b < 0
        if is_neg:
            at = -t
        else:
            assert t.a > 0
            at = t

        y0 = mp.iv.mpf("0.08")
        if at.b <= y0.a:
            arch_int = _arch_screw_small_taylor(a, at, at, D=78)
        else:
            arch_int = _arch_screw_small_taylor(a, at, y0, D=78)
            panel_bounds = [
                mp.iv.mpf("0.08"), mp.iv.mpf("0.14"), mp.iv.mpf("0.24"),
                mp.iv.mpf("0.40"), mp.iv.mpf("0.68"), mp.iv.mpf("1.15"),
                mp.iv.mpf("1.8"), mp.iv.mpf("2.5"),
            ]
            alpha = -(mp.iv.mpf("0.5") + a)

            def integrand_c(z: Any) -> Any:
                return (at / 2) * mp.iv.exp(-2 * z) / z - (at - z) * mp.iv.exp(alpha * z) / (1 - mp.iv.exp(-2 * z))

            for p_a, p_b in zip(panel_bounds[:-1], panel_bounds[1:]):
                if p_a.a >= at.b:
                    break
                cur_b = at if at.b <= p_b.a else p_b
                if cur_b.a > p_a.b:
                    # Choose safe rho_val <= 3.5 preserving Re(z) > 0 on cur_b
                    mid_p = (p_a + cur_b) / 2
                    half_p = (cur_b - p_a) / 2
                    ratio_lim = mid_p / half_p  # require (rho + 1/rho)/2 < ratio_lim
                    # Default 3.5 needs ratio_lim > 1.9; if smaller, use 2.2
                    rho_use = 3.5 if ratio_lim.a > 2.0 else 2.2
                    iv_p, _ = iv_quad_bernstein_err(integrand_c, p_a, cur_b, xs_gl, ws_gl, rho_val=rho_use, n_arc=10)
                    arch_int += iv_p.real

        val_real = (at / 2) * mp.iv.log(mp.iv.mpf(q) / mp.iv.pi) + arch_int + (at / 2) * iv_gammainc_0(2 * at)
        if q == 1:
            val_real += 4 * (mp.iv.exp(at / 2) + mp.iv.exp(-at / 2) - 2)

        res = mp.iv.mpc(val_real)
        for n, p in vm_full:
            ln_n = mp.iv.log(mp.iv.mpf(n))
            if ln_n.a >= at.b:
                break
            c = iv_chi_val(cname, n)
            if c == 0:
                continue
            if is_neg:
                c = iv_conj(c)
            wt = mp.iv.log(mp.iv.mpf(p)) / mp.iv.sqrt(mp.iv.mpf(n))
            res -= wt * c * (at - ln_n)
    finally:
        mp.iv.dps = old
    return +res


# ---------------------------------------------------------------------------
# Interval LDL^H and Linear Algebra Certification
# ---------------------------------------------------------------------------

def iv_ldl_hermitian(G_iv: Any) -> Tuple[Any, List[Any]]:
    """
    Rigorous Hermitian interval LDL^H factorization: G = L * diag(D) * L^H.
    All off-diagonal imaginary diagonal parts are symmetrized via 0.5*(G + G^H).
    Returns (L_iv, D_list).
    """
    N = G_iv.rows
    L = mp.iv.eye(N)
    D: List[Any] = [mp.iv.mpf(0)] * N
    for j in range(N):
        s = G_iv[j, j].real
        for k in range(j):
            lk = L[j, k]
            s -= D[k] * (lk.real ** 2 + lk.imag ** 2)
        D[j] = s
        if s.a <= 0:
            # Stop early or keep going so caller inspects pivots
            return L, D
        for i in range(j + 1, N):
            s_ij = G_iv[i, j]
            for k in range(j):
                s_ij -= L[i, k] * D[k] * iv_conj(L[j, k])
            L[i, j] = s_ij / s
    return L, D


def iv_lower_tri_inv(L_iv: Any) -> Any:
    """Invert lower triangular interval matrix by forward substitution."""
    N = L_iv.rows
    Linv = mp.iv.zeros(N, N)
    for j in range(N):
        Linv[j, j] = 1 / L_iv[j, j]
        for i in range(j + 1, N):
            s = mp.iv.mpf(0)
            for k in range(j, i):
                s -= L_iv[i, k] * Linv[k, j]
            Linv[i, j] = s / L_iv[i, i]
    return Linv


def iv_mat_mul(A: Any, B: Any) -> Any:
    r, m, c = A.rows, A.cols, B.cols
    C = mp.iv.zeros(r, c)
    for i in range(r):
        for j in range(c):
            s = mp.iv.mpf(0)
            for k in range(m):
                s += A[i, k] * B[k, j]
            C[i, j] = s
    return C


def iv_mat_transpose(A: Any) -> Any:
    T = mp.iv.zeros(A.cols, A.rows)
    for i in range(A.rows):
        for j in range(A.cols):
            T[j, i] = A[i, j]
    return T


def iv_symmetrize_real(A: Any) -> Any:
    N = A.rows
    S = mp.iv.zeros(N, N)
    for i in range(N):
        S[i, i] = A[i, i].real
        for j in range(i + 1, N):
            v = (A[i, j].real + A[j, i].real) / 2
            S[i, j] = v
            S[j, i] = v
    return S


# ---------------------------------------------------------------------------
# Part 2: Suzuki Compressed Inverse Operator B_{chi, tau} at tau = 2.5
# ---------------------------------------------------------------------------

def iv_precompute_tau25_geometry(
    ms: Sequence[int],
    xs_gl: Sequence[Any],
    ws_gl: Sequence[Any],
) -> Dict[str, Any]:
    """
    Precompute purely arithmetic tau = 2.5 geometry in mp.iv (WORK_DPS -> TARGET_DPS):
      - Archimedean quadrature nodes/weights on [0, 5.0] with rigorous Bernstein bounds
        per frequency m in ms!
      - Prime power nodes n = p^r <= 148.
    """
    old = mp.iv.dps
    mp.iv.dps = WORK_DPS
    try:
        tau = mp.iv.mpf("2.5")
        L = 2 * tau  # 5.0
        domega = mp.iv.pi / tau
        omegas = [m * domega for m in ms]
        N = len(ms)

        # Compute exact Taylor contribution on [0, y0] and Bernstein GL on [y0, 5.0]
        # Specifically for each parity a in {0, 1} and each omega_m:
        #   I_m(a) = int_0^L [ e^{-2y}/y - 2*cos(omega_m*y)*e^{-(1/2+a)*y}/(1-e^{-2y}) ] dy + Gamma(0, 2L)
        #   I_m_diag(a) = int_0^L [ e^{-2y}/y - 2*(L - y)/tau * cos(omega_m*y)*e^{-(1/2+a)*y}/(1-e^{-2y}) ] dy + Gamma(0, 2L)
        #   A_imag_m(a) = int_0^L [ +i * sin(omega_m*y) * e^{-(1/2+a)*y}/(1-e^{-2y}) ] dy
        #   (Actually A_vec_arch(m, a) = -int_0^L e^{-i*omega_m*y} * e^{-(1/2+a)*y}/(1-e^{-2y}) dy;
        #    for q=1 add +2*cosh(y/2) * e^{-i*omega_m*y}!)
        tail_gam0 = iv_gammainc_0(2 * L)
        y0 = mp.iv.mpf("0.08")
        R_c = mp.iv.mpf("2.2")
        D_t = 78

        B_ser = [mp.iv.mpf(0)] * (D_t + 2)
        B_ser[0] = mp.iv.mpf(1)
        B_ser[1] = mp.iv.mpf(1)
        for m_k in range(1, (D_t + 1) // 2 + 1):
            if 2 * m_k <= D_t + 1:
                B_ser[2 * m_k] = (
                    iv_mpf_from_frac(_B_RAT[2 * m_k])
                    * (mp.iv.mpf(2) ** (2 * m_k))
                    / mp.iv.mpf(math.factorial(2 * m_k))
                )

        # int_0^{y0} (e^{-2y}-1)/y dy
        int_e2m1_y = mp.iv.mpf(0)
        ypow = y0
        af = mp.iv.mpf(1)
        for k in range(D_t + 1):
            af = af * (-2) / (k + 1)
            int_e2m1_y += af * ypow / (k + 1)
            ypow *= y0
        M_e2 = (mp.iv.exp(2 * R_c) + 1) / R_c
        err_e2 = (M_e2 * ((y0 / R_c) ** (D_t + 1)) * y0 / ((D_t + 2) * (1 - y0 / R_c))).b
        int_e2m1_y += mp.iv.mpf([-err_e2, err_e2])

        # Compute min_{ |z|=2.2 } |1 - e^{-2z}| rigorously via 24 arcs once
        min_1me2z = mp.iv.mpf("1e9")
        dth = 2 * mp.iv.pi / 24
        for k in range(24):
            th = mp.iv.mpf([k, k + 1]) * dth
            z = R_c * mp.iv.mpc(mp.iv.cos(th), mp.iv.sin(th))
            v = abs(1 - mp.iv.exp(-2 * z)).a
            if v < min_1me2z.a:
                min_1me2z = mp.iv.mpf(v)

        panels = [
            mp.iv.mpf("0.08"), mp.iv.mpf("0.14"), mp.iv.mpf("0.24"),
            mp.iv.mpf("0.40"), mp.iv.mpf("0.68"), mp.iv.mpf("1.15"),
            mp.iv.mpf("1.8"), mp.iv.mpf("2.5"), mp.iv.mpf("3.3"),
            mp.iv.mpf("4.1"), mp.iv.mpf("5.0"),
        ]

        # Precompute panel quadrature nodes & Bernstein geometry once
        n_gl = len(xs_gl)
        rho_b = mp.iv.mpf("3.5")
        inv_rho_b = 1 / rho_b
        r_plus_b = (rho_b + inv_rho_b) / 2
        r_minus_b = (rho_b - inv_rho_b) / 2
        w_err_gl = abs(sum(ws_gl) - 2)
        node_err_gl = mp.iv.mpf(str(2 * n_gl * max(float(x.delta) for x in xs_gl)))
        bern_pref = 4 / (rho_b ** (2 * n_gl)) * (rho_b / (rho_b - 1)) * (1 + mp.iv.mpf(1) / (4 * n_gl * n_gl - 1))

        panel_data = []
        for p_a, p_b in zip(panels[:-1], panels[1:]):
            mid = (p_a + p_b) / 2
            half = (p_b - p_a) / 2
            y_pts = [mid + half * xj for xj in xs_gl]
            w_pts = [half * wj for wj in ws_gl]
            z_re_min = mid - half * r_plus_b
            z_re_max = mid + half * r_plus_b
            z_im_max = half * r_minus_b
            assert z_re_min.a > 0, f"Ellipse hits 0 on [{p_a}, {p_b}]"
            assert z_im_max.b < 3.0, f"Ellipse too wide on [{p_a}, {p_b}]"
            denom_min = 1 - mp.iv.exp(-2 * z_re_min)
            e2y_over_y_vals = [wp * mp.iv.exp(-2 * yp) / yp for yp, wp in zip(y_pts, w_pts)]
            panel_data.append((half, y_pts, w_pts, z_re_min, z_re_max, z_im_max, denom_min, e2y_over_y_vals))

        # Exact closed-form q=1 pole integrals
        def exact_pole_integrals(om_iv: Any) -> Tuple[Any, Any]:
            p_diag = mp.iv.mpf(0)
            p_aim = mp.iv.mpf(0)
            for lam_r in (mp.iv.mpf("0.5"), mp.iv.mpf("-0.5")):
                lam = mp.iv.mpc(lam_r, om_iv)
                eL = mp.iv.exp(lam * L)
                I0 = (eL - 1) / lam
                I1 = (eL - 1 - lam * L) / (lam * lam)
                p_diag += (I1 / tau).real
                p_aim -= I0.imag
            return p_diag, p_aim

        arch_diag_by_qa: Dict[Tuple[int, int], List[Any]] = {(0, 0): [], (0, 1): [], (1, 0): [], (1, 1): []}
        arch_aim_by_qa: Dict[Tuple[int, int], List[Any]] = {(0, 0): [], (0, 1): [], (1, 0): [], (1, 1): []}

        pole_d_list = []
        pole_a_list = []
        for om in omegas:
            pd, pa = exact_pole_integrals(om)
            pole_d_list.append(pd)
            pole_a_list.append(pa)

        for a_par in (0, 1):
            alpha = -(mp.iv.mpf("0.5") + a_par)
            E_ser = [mp.iv.mpf(0)] * (D_t + 2)
            E_ser[0] = mp.iv.mpf(1)
            for k in range(1, D_t + 2):
                E_ser[k] = E_ser[k - 1] * alpha / k
            BE_ser = j_mul(B_ser, E_ser)

            for m_idx, om in enumerate(omegas):
                C_ser = [mp.iv.mpf(0)] * (D_t + 2)
                S_ser = [mp.iv.mpf(0)] * (D_t + 2)
                C_ser[0] = mp.iv.mpf(1)
                om_pow = mp.iv.mpf(1)
                fact_k = mp.iv.mpf(1)
                for k in range(1, D_t + 2):
                    om_pow *= om
                    fact_k *= k
                    if k % 2 == 0:
                        sgn = 1 if (k // 2) % 2 == 0 else -1
                        C_ser[k] = sgn * om_pow / fact_k
                    else:
                        sgn = 1 if ((k - 1) // 2) % 2 == 0 else -1
                        S_ser[k] = sgn * om_pow / fact_k

                L_fac = [mp.iv.mpf(1), -1 / L] + [mp.iv.mpf(0)] * D_t
                prod_d = j_mul(L_fac, j_mul(C_ser, BE_ser))
                int_d0 = int_e2m1_y
                yp = y0
                for k in range(D_t + 1):
                    int_d0 += (-prod_d[k + 1]) * yp / (k + 1)
                    yp *= y0
                M_d_c = (
                    (mp.iv.exp(2 * R_c) + 1) / R_c
                    + (1 + R_c / L) * mp.iv.exp(abs(om) * R_c + abs(alpha) * R_c) * (2 / min_1me2z)
                )
                err_d0 = (M_d_c * ((y0 / R_c) ** (D_t + 1)) * y0 / ((D_t + 2) * (1 - y0 / R_c))).b
                int_d0 += mp.iv.mpf([-err_d0, err_d0])

                S_over_y = S_ser[1 : D_t + 2]
                prod_a = j_mul(S_over_y, BE_ser[: D_t + 1])
                int_a0 = mp.iv.mpf(0)
                yp = y0
                for k in range(D_t + 1):
                    int_a0 += mp.iv.mpf("0.5") * prod_a[k] * yp / (k + 1)
                    yp *= y0
                M_a_c = mp.iv.exp(abs(om) * R_c + abs(alpha) * R_c) / min_1me2z
                err_a0 = (M_a_c * ((y0 / R_c) ** (D_t + 1)) * y0 / ((D_t + 2) * (1 - y0 / R_c))).b
                int_a0 += mp.iv.mpf([-err_a0, err_a0])

                int_d_tail = mp.iv.mpf(0)
                int_a_tail = mp.iv.mpf(0)
                abs_om = abs(om)
                for (half, y_pts, w_pts, z_re_min, z_re_max, z_im_max, denom_min, e2y_y) in panel_data:
                    qd = mp.iv.mpf(0)
                    qa = mp.iv.mpf(0)
                    for yp_i, wp_i, w_e2 in zip(y_pts, w_pts, e2y_y):
                        kern = wp_i * mp.iv.exp(alpha * yp_i) / (1 - mp.iv.exp(-2 * yp_i))
                        arg = om * yp_i
                        qd += w_e2 - ((L - yp_i) / tau) * mp.iv.cos(arg) * kern
                        qa += mp.iv.sin(arg) * kern
                    # Rigorous Bernstein-ellipse upper bounds on E_{3.5}
                    # |cos(om*z)|, |sin(om*z)| <= exp(|om| * z_im_max)
                    # |L - z| <= L + z_re_max + z_im_max (actually |(L - x) - i*y| <= max(|L-z_re_min|, |L-z_re_max|) + z_im_max)
                    # |1 - e^{-2z}| >= 1 - e^{-2*z_re_min} = denom_min
                    exp_om_al = mp.iv.exp(abs_om * z_im_max + alpha * z_re_min)
                    l_bnd = max(abs(L - z_re_min), abs(L - z_re_max)) + z_im_max
                    Md = mp.iv.exp(-2 * z_re_min) / z_re_min + (l_bnd / tau) * exp_om_al / denom_min
                    Ma = exp_om_al / denom_min
                    ed = (half * (bern_pref * Md + Md * (w_err_gl + node_err_gl))).b
                    ea = (half * (bern_pref * Ma + Ma * (w_err_gl + node_err_gl))).b
                    int_d_tail += qd + mp.iv.mpf([-ed, ed])
                    int_a_tail += qa + mp.iv.mpf([-ea, ea])

                total_d = int_d0 + int_d_tail + tail_gam0
                total_a = int_a0 + int_a_tail

                arch_diag_by_qa[(0, a_par)].append(total_d)
                arch_aim_by_qa[(0, a_par)].append(total_a)
                arch_diag_by_qa[(1, a_par)].append(total_d + pole_d_list[m_idx])
                arch_aim_by_qa[(1, a_par)].append(total_a + pole_a_list[m_idx])

        # Prime power table for p^r <= 148
        N_max = 148
        vm = von_mangoldt_table(N_max)
        p_ns = [n for n, _ in vm]
        p_xs = [mp.iv.log(mp.iv.mpf(n)) for n, _ in vm]
        p_wts = [mp.iv.log(mp.iv.mpf(p)) / mp.iv.sqrt(mp.iv.mpf(n)) for n, p in vm]
    finally:
        mp.iv.dps = old

    return {
        "tau": +tau,
        "L": +L,
        "domega": +domega,
        "ms": list(ms),
        "omegas": [+w for w in omegas],
        "arch_diag_by_qa": {k: [+v for v in vs] for k, vs in arch_diag_by_qa.items()},
        "arch_aim_by_qa": {k: [+v for v in vs] for k, vs in arch_aim_by_qa.items()},
        "p_ns": p_ns,
        "p_xs": [+x for x in p_xs],
        "p_wts": [+w for w in p_wts],
    }


def iv_assemble_suzuki_GM(
    cname: str,
    geom: Dict[str, Any],
    c0_log_deriv_iv: Any,
) -> Tuple[Any, Any]:
    """
    Assemble G_{chi, tau} and M_{chi, tau} at tau = 2.5 purely in mp.iv (dps=65).
    """
    spec = CHARACTERS[cname]
    q1 = 1 if spec.q == 1 else 0
    tau = geom["tau"]
    L = geom["L"]
    ms = geom["ms"]
    omegas = geom["omegas"]
    N = len(ms)
    idx0 = ms.index(0)

    arch_d = geom["arch_diag_by_qa"][(q1, spec.a)]
    arch_a = geom["arch_aim_by_qa"][(q1, spec.a)]
    log_qp = mp.iv.log(mp.iv.mpf(spec.q) / mp.iv.pi)

    p_ns = geom["p_ns"]
    p_xs = geom["p_xs"]
    p_wts = geom["p_wts"]
    p_chis = [iv_chi_val(cname, n) for n in p_ns]

    G = mp.iv.zeros(N, N)
    A_im = [mp.iv.mpf(0)] * N

    for i, (m, om) in enumerate(zip(ms, omegas)):
        dv = log_qp + arch_d[i]
        av_im = arch_a[i]
        for n_p, x, pw, c in zip(p_ns, p_xs, p_wts, p_chis):
            if c == 0:
                continue
            # exp(-i * om * x) = cos(om*x) - i*sin(om*x)
            arg = om * x
            ce = c * mp.iv.mpc(mp.iv.cos(arg), -mp.iv.sin(arg))
            dv -= 2 * pw * ((L - x) / L) * ce.real
            av_im -= pw * ce.imag
        G[i, i] = dv
        A_im[i] = av_im

    for i in range(N):
        for j in range(i + 1, N):
            sgn = 1 if ((ms[j] - ms[i]) % 2 == 0) else -1
            v = sgn * (A_im[j] - A_im[i]) / (tau * (omegas[j] - omegas[i]))
            G[i, j] = v
            G[j, i] = v

    if spec.is_real:
        M00 = mp.iv.mpf(0)
    else:
        M00 = -c0_log_deriv_iv * L
        for n_p, x, pw, c in zip(p_ns, p_xs, p_wts, p_chis):
            if c == 0:
                continue
            fac = ((L - x) ** 2) / (2 * L)
            # -i * pw * fac * (c - conj(c)) = 2 * pw * fac * Im(c)
            M00 += 2 * pw * fac * c.imag

    M = mp.iv.zeros(N, N)
    M[idx0, idx0] = M00
    for i, m in enumerate(ms):
        for j, n in enumerate(ms):
            if m != 0:
                sgn_m = -1 if (m % 2) else 1
                M[i, j] = (tau / (m * mp.iv.pi)) * (G[i, j] - sgn_m * G[idx0, j])
            elif n != 0:
                sgn_n = -1 if (n % 2) else 1
                M[i, j] = (tau / (n * mp.iv.pi)) * (G[idx0, j] - sgn_n * G[idx0, idx0])
    return G, M


def iv_certify_compressed_trace(
    G_iv: Any,
    M_iv: Any,
) -> Dict[str, Any]:
    """
    Rigorous interval certification of generalized eigenvalues and traces of (M, G)
    via exact pre-congruence whitening U_0 = Q_0^T L_0^{-1} (computed at WORK_DPS):
      1. Compute approximate U_0 in mp.mp (WORK_DPS) so U_0 G U_0^T ~ I_N and
         U_0 M U_0^T ~ Lambda_0 (diagonal).
      2. Form G_tilde_iv = 0.5*(U_0 G_iv U_0^T + ...^T) and M_tilde_iv = 0.5*(U_0 M_iv U_0^T + ...^T)
         strictly in mp.iv (dps=65).
      3. Run interval Cholesky G_tilde_iv = L_tilde_iv L_tilde_iv^T (which loses ZERO
         digits since G_tilde_iv ~ I_N, and proves both U_0 invertible and G > 0!).
      4. Form B_tilde_iv = L_tilde_iv^{-1} M_tilde_iv L_tilde_iv^{-T} (nearly diagonal!),
         compute Gershgorin eigenvalue enclosures AND exact trace powers Tr(B_tilde^{2k}).
    """
    N = G_iv.rows
    with mp.workdps(WORK_DPS):
        G_mp = mp.matrix([[mp.make_mpf(iv_midpoint_mpf(G_iv[i, j])._mpi_[0]) for j in range(N)] for i in range(N)])
        M_mp = mp.matrix([[mp.make_mpf(iv_midpoint_mpf(M_iv[i, j])._mpi_[0]) for j in range(N)] for i in range(N)])
        L_mp = mp.cholesky(G_mp)
        Linv_mp = L_mp ** -1
        B_mp = mp.mpf("0.5") * (Linv_mp * M_mp * Linv_mp.T + (Linv_mp * M_mp * Linv_mp.T).T)
        _, Q_mp = mp.eigsy(B_mp)
        U_mp = Q_mp.T * Linv_mp
        U0_iv = mp.iv.matrix([[mp.iv.mpf(mp.nstr(U_mp[i, j], WORK_DPS - 3)) for j in range(N)] for i in range(N)])

    U0T_iv = iv_mat_transpose(U0_iv)
    G_tilde = iv_symmetrize_real(iv_mat_mul(iv_mat_mul(U0_iv, G_iv), U0T_iv))
    M_tilde = iv_symmetrize_real(iv_mat_mul(iv_mat_mul(U0_iv, M_iv), U0T_iv))

    # Interval Cholesky on G_tilde ~ I_N
    L_iv = mp.iv.zeros(N, N)
    for i in range(N):
        for j in range(i):
            s = G_tilde[i, j]
            for k in range(j):
                s -= L_iv[i, k] * L_iv[j, k]
            L_iv[i, j] = s / L_iv[j, j]
        s = G_tilde[i, i]
        for k in range(i):
            s -= L_iv[i, k] ** 2
        assert s.a > 0, f"Whitened Cholesky pivot {i} non-positive: {s}"
        L_iv[i, i] = mp.iv.sqrt(s)

    Linv_iv = iv_lower_tri_inv(L_iv)
    B_tilde = iv_symmetrize_real(iv_mat_mul(iv_mat_mul(Linv_iv, M_tilde), iv_mat_transpose(Linv_iv)))

    # Interval Gershgorin disks on B_tilde (already nearly diagonal!)
    gersh_eigs = []
    for i in range(N):
        rad = sum(abs(B_tilde[i, j]).b for j in range(N) if j != i)
        gersh_eigs.append(B_tilde[i, i] + mp.iv.mpf([-rad, rad]))
    gersh_eigs.sort(key=lambda iv: abs(float(iv.mid)), reverse=True)

    # Exact trace powers via direct matrix multiplication on nearly-diagonal B_tilde
    B2 = iv_mat_mul(B_tilde, B_tilde)
    B4 = iv_mat_mul(B2, B2)
    B6 = iv_mat_mul(B4, B2)

    traces = {
        1: sum(B2[i, i].real for i in range(N)),
        2: sum(B4[i, i].real for i in range(N)),
        3: sum(B6[i, i].real for i in range(N)),
    }
    gersh_traces = {}
    for k in (1, 2, 3):
        gt = mp.iv.mpf(0)
        for lam_iv in gersh_eigs:
            if lam_iv.a <= 0 <= lam_iv.b:
                m_abs = max(abs(lam_iv.a), abs(lam_iv.b))
                gt += mp.iv.mpf([0, m_abs ** (2 * k)])
            else:
                gt += lam_iv ** (2 * k)
        gersh_traces[k] = gt
        assert traces[k].a <= gersh_traces[k].b and gersh_traces[k].a <= traces[k].b

    max_off_gtilde = max(
        (abs(G_tilde[i, j] - (1 if i == j else 0)).b for i in range(N) for j in range(N)),
        default=0.0,
    )
    return {
        "L_min_diag": min(L_iv[i, i].a for i in range(N)),
        "eps_Q_orth": float(max_off_gtilde),
        "gersh_top6": gersh_eigs[:6],
        "traces_2k": traces,
        "gersh_traces_2k": gersh_traces,
    }


def run_certificate_c3() -> Dict[str, Any]:
    t0 = time.time()
    mp.iv.dps = TARGET_DPS
    print("[C3] Computing verified Gauss-Legendre nodes (n=72) and tau=2.5 geometry...")
    xs_gl, ws_gl = iv_leggauss(72)
    vm_148 = von_mangoldt_table(148)

    bench_chars = ["zeta", "chi_m4", "chi_5_1"]
    # Reference first positive zeros (for interval Newton enclosing exact gamma_1!)
    zero_seeds = {"zeta": 14.13472514, "chi_m4": 6.02094890, "chi_5_1": 6.18357820}

    # 1. Suzuki screw function Hermiticity & screw-increment Gram matrix
    screw_points = ["0.3", "0.7", "1.25", "1.8", "2.5"]
    gram_grid_strs = ["-1.25", "-0.85", "-0.45", "-0.15", "0.15", "0.45", "0.85", "1.25"]
    gram_grid = [mp.iv.mpf(s) for s in gram_grid_strs]
    screw_results: Dict[str, Any] = {}

    for cname in bench_chars:
        herm_checks = []
        max_herm_width = 0.0
        for ts in screw_points:
            t_p = mp.iv.mpf(ts)
            psi_p = iv_suzuki_screw(cname, t_p, xs_gl, ws_gl, vm_148)
            psi_m = iv_suzuki_screw(cname, -t_p, xs_gl, ws_gl, vm_148)
            diff = psi_m - iv_conj(psi_p)
            assert (0 in diff.real) and (0 in diff.imag), f"Screw Hermiticity failed for {cname} at t={ts}"
            w_tot = max(float(diff.real.delta), float(diff.imag.delta))
            max_herm_width = max(max_herm_width, w_tot)
            herm_checks.append({
                "t": ts,
                "psi_re_lo": iv_lo_str(psi_p.real, 62),
                "psi_re_hi": iv_hi_str(psi_p.real, 62),
                "psi_im_lo": iv_lo_str(psi_p.imag, 62),
                "psi_im_hi": iv_hi_str(psi_p.imag, 62),
                "herm_diff_contains_zero": True,
                "herm_diff_width": w_tot,
            })

        # Screw-increment Gram matrix on gram_grid + zero-row check
        M_g = len(gram_grid)
        psi_u = [iv_suzuki_screw(cname, u, xs_gl, ws_gl, vm_148) for u in gram_grid]
        # Zero-row check G_screw(0, u_k) = 0 + conj(Psi(u_k)) - Psi(-u_k) ni 0
        for idx_k, u in enumerate(gram_grid):
            zrow = iv_conj(psi_u[idx_k]) - iv_suzuki_screw(cname, -u, xs_gl, ws_gl, vm_148)
            assert (0 in zrow.real) and (0 in zrow.imag)

        Gs = mp.iv.zeros(M_g, M_g)
        for j in range(M_g):
            Gs[j, j] = psi_u[j] + iv_conj(psi_u[j])
            for k in range(j + 1, M_g):
                diff_uk = gram_grid[j] - gram_grid[k]
                psi_diff = iv_suzuki_screw(cname, diff_uk, xs_gl, ws_gl, vm_148)
                Gs[j, k] = psi_u[j] + iv_conj(psi_u[k]) - psi_diff
                Gs[k, j] = psi_u[k] + iv_conj(psi_u[j]) - iv_conj(psi_diff)

        # Check Hermiticity of Gs and LDL^* strict positivity
        gs_herm_max_w = 0.0
        for j in range(M_g):
            for k in range(j, M_g):
                hd = Gs[j, k] - iv_conj(Gs[k, j])
                assert (0 in hd.real) and (0 in hd.imag)
                gs_herm_max_w = max(gs_herm_max_w, float(hd.real.delta), float(hd.imag.delta))

        _, D_screw = iv_ldl_hermitian(Gs)
        min_d_lo = min(d.real.a for d in D_screw)
        assert min_d_lo > 0, f"Screw Gram LDL pivot <= 0 for {cname}: {min_d_lo}"

        screw_results[cname] = {
            "hermiticity_points": herm_checks,
            "max_hermiticity_diff_width": max_herm_width,
            "screw_gram_grid_size": M_g,
            "screw_gram_hermiticity_contains_zero": True,
            "screw_gram_hermiticity_max_width": gs_herm_max_w,
            "screw_gram_min_pivot_lo": iv_lo_str(min_d_lo, 60),
            "screw_gram_min_pivot_float": iv_lo_float(min_d_lo),
            "screw_gram_all_pivots_strictly_positive": True,
            "screw_gram_max_pivot_width": max(float(d.real.delta) for d in D_screw),
        }
        print(f"  [C3-screw] {cname:8s}: min_pivot={float(min_d_lo):.3e}, herm_w={max_herm_width:.2e}")

    # 2. Compressed Suzuki trace-power simplicity inequality at tau = 2.5
    # Frequency grids keeping cond(G) <= 1e12 (>50 digits) while certifying W_cert > gamma_1
    ms_by_char = {
        "zeta": sorted([0, -6, 6, -10, 10, -12, 12, -14, 14, -17, 17, -20, 20, -24, 24, -28, 28, -32, 32]),
        "chi_m4": sorted([0, -3, 3, -5, 5, -8, 8, -11, 11, -13, 13, -15, 15, -18, 18, -22, 22, -26, 26, -30, 30]),
        "chi_5_1": sorted([0, -3, 3, -5, 5, -8, 8, -11, 11, -13, 13, -15, 15, -18, 18, -22, 22, -26, 26, -30, 30]),
    }
    all_ms = sorted(set(m for v in ms_by_char.values() for m in v))
    geom_all = iv_precompute_tau25_geometry(all_ms, xs_gl, ws_gl)

    def slice_geom(ms_sub: List[int]) -> Dict[str, Any]:
        idx_map = [all_ms.index(m) for m in ms_sub]
        return {
            "tau": geom_all["tau"],
            "L": geom_all["L"],
            "domega": geom_all["domega"],
            "ms": list(ms_sub),
            "omegas": [geom_all["omegas"][i] for i in idx_map],
            "arch_diag_by_qa": {k: [v[i] for i in idx_map] for k, v in geom_all["arch_diag_by_qa"].items()},
            "arch_aim_by_qa": {k: [v[i] for i in idx_map] for k, v in geom_all["arch_aim_by_qa"].items()},
            "p_ns": geom_all["p_ns"],
            "p_xs": geom_all["p_xs"],
            "p_wts": geom_all["p_wts"],
        }

    simplicity_results: Dict[str, Any] = {}
    for cname in bench_chars:
        ms_grid = ms_by_char[cname]
        geom = slice_geom(ms_grid)
        spec = CHARACTERS[cname]
        tm = iv_taylor_moments(cname, z0_str="0")
        gamma1_iv = iv_enclose_lowest_zero(cname, zero_seeds[cname])
        G_iv, M_iv = iv_assemble_suzuki_GM(cname, geom, tm["c0_log_deriv"])

        cert_full = iv_certify_compressed_trace(G_iv, M_iv)
        # Prime-only codimension-1 subspace (drop m=0)
        idx0 = ms_grid.index(0)
        N_full = len(ms_grid)
        sub_idx = [i for i in range(N_full) if i != idx0]
        G_sub = mp.iv.zeros(N_full - 1, N_full - 1)
        M_sub = mp.iv.zeros(N_full - 1, N_full - 1)
        for ii, i in enumerate(sub_idx):
            for jj, j in enumerate(sub_idx):
                G_sub[ii, jj] = G_iv[i, j]
                M_sub[ii, jj] = M_iv[i, j]
        cert_sub = iv_certify_compressed_trace(G_sub, M_sub)

        c_chi = 2 if spec.is_real else 1
        k_records = {}
        best_W_lo = mp.iv.mpf(0)
        best_k = 0
        for k in (1, 2, 3):
            Sk_iv = tm["S_k"][k]
            Tr_iv = cert_full["traces_2k"][k]
            Tr_sub_iv = cert_sub["traces_2k"][k]
            D_iv = Sk_iv - Tr_iv
            D_sub_iv = Sk_iv - Tr_sub_iv
            assert D_iv.a > 0, f"Defect <= 0 for {cname} k={k}: {D_iv}"
            assert D_sub_iv.a > 0, f"Prime-only defect <= 0 for {cname} k={k}: {D_sub_iv}"
            # Compute W_cert = (c_chi / D_iv)^(1/(2k)) via exp(log(...)/(2k))
            W_iv = mp.iv.exp(mp.iv.log(mp.iv.mpf(c_chi) / D_iv) / (2 * k))
            W_sub_iv = mp.iv.exp(mp.iv.log(mp.iv.mpf(c_chi) / D_sub_iv) / (2 * k))
            if W_iv.a > best_W_lo.a:
                best_W_lo = mp.iv.mpf(W_iv.a)
                best_k = k

            k_records[str(k)] = {
                "S_k_lo": iv_lo_str(Sk_iv, 60),
                "S_k_hi": iv_hi_str(Sk_iv, 60),
                "S_k_width": float(Sk_iv.delta),
                "Tr_B2k_lo": iv_lo_str(Tr_iv, 60),
                "Tr_B2k_hi": iv_hi_str(Tr_iv, 60),
                "Tr_B2k_width": float(Tr_iv.delta),
                "Tr_Bsub2k_lo": iv_lo_str(Tr_sub_iv, 60),
                "Tr_Bsub2k_hi": iv_hi_str(Tr_sub_iv, 60),
                "D_tau_k_lo": iv_lo_str(D_iv, 60),
                "D_tau_k_hi": iv_hi_str(D_iv, 60),
                "D_tau_k_width": float(D_iv.delta),
                "D_tau_k_strictly_positive": bool(D_iv.a > 0),
                "W_cert_lo": iv_lo_str(W_iv, 60),
                "W_cert_hi": iv_hi_str(W_iv, 60),
                "W_cert_width": float(W_iv.delta),
                "W_prime_only_lo": iv_lo_str(W_sub_iv, 60),
                "W_prime_only_hi": iv_hi_str(W_sub_iv, 60),
            }

        W_sub_best_lo = max(mp.iv.mpf(k_records[str(k)]["W_prime_only_lo"]).a for k in (1, 2, 3))
        assert best_W_lo.a > gamma1_iv.b, f"Certified window {best_W_lo} did not exceed gamma_1 {gamma1_iv.b} for {cname}"
        assert W_sub_best_lo > gamma1_iv.b

        simplicity_results[cname] = {
            "tau": 2.5,
            "N_basis": len(ms_grid),
            "prime_power_cutoff": 148,
            "c_chi": c_chi,
            "gamma_1_exact_lo": iv_lo_str(gamma1_iv, 60),
            "gamma_1_exact_hi": iv_hi_str(gamma1_iv, 60),
            "eps_Q_orth": cert_full["eps_Q_orth"],
            "best_k": best_k,
            "W_cert_best_lo": iv_lo_str(best_W_lo, 60),
            "W_cert_best_float": iv_lo_float(best_W_lo),
            "W_prime_only_best_float": float(W_sub_best_lo),
            "certifies_gamma1_simple": bool(best_W_lo.a > gamma1_iv.b),
            "prime_only_certifies_gamma1_simple": bool(W_sub_best_lo > gamma1_iv.b),
            "by_k": k_records,
        }
        print(
            f"  [C3-trace] {cname:8s}: D3 in [{float(k_records['3']['D_tau_k_lo']):.6e}, {float(k_records['3']['D_tau_k_hi']):.6e}] "
            f"(w={k_records['3']['D_tau_k_width']:.2e}), W_cert_lo={iv_lo_float(best_W_lo):.6f} > gamma_1={iv_hi_float(gamma1_iv):.6f}"
        )

    elapsed = round(time.time() - t0, 3)
    return {
        "certificate": "C3_suzuki_simplicity",
        "iv_dps": TARGET_DPS,
        "work_dps": WORK_DPS,
        "elapsed_seconds": elapsed,
        "all_passed": True,
        "screw_function": screw_results,
        "trace_power_simplicity": simplicity_results,
    }


if __name__ == "__main__":
    res = run_certificate_c3()
    print(f"[C3] PASSED all 65-digit interval checks in {res['elapsed_seconds']}s.")
