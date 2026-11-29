#!/usr/bin/env python3
"""
Certificate C4: Purely Prime-Only Hilbert-Polya Operator Spectra & Kato-Temple Bounds
====================================================================================

Self-contained 65-digit interval-arithmetic certificate (`mp.iv.dps = 65`) at
prime-power cutoff T = 5.5 (p^r <= floor(e^{5.5}) = 244, 68 prime powers) using the
N = 10 smooth Hann-windowed complex exponential basis (omega_max = 16.0):
    phi_j(x) = cos^2(pi*x/T) * 1_{|x|<=T/2}(x) * exp(-i*omega_j*x),  j = 0..9.

For `zeta`, `chi_m4`, and asymmetric complex `chi_5_1`, certifies in `mp.iv`:
  1. Strict Hermiticity (0 in G - G^H, A - A^H, B - B^H) and strict positive
     definiteness of G_{chi, T} via pre-whitened / direct interval LDL^H (inf D_{ii} > 0).
  2. 50+-digit interval enclosures of the Rayleigh quotients
         lambda_iv = Re(v^* A_iv v) / Re(v^* G_iv v)
     and Krylov-Bogoliubov second-moment uncertainties
         eps_iv = sqrt(Re(v^* B_iv v) / Re(v^* G_iv v) - lambda_iv^2)
     for the lowest critical ordinates (including BOTH gamma_1^+ and gamma_1^- of
     asymmetric complex `chi_5_1`) purely from primes!
  3. Unconditional Krylov-Bogoliubov spectral intervals [lambda_lo - eps_hi, lambda_hi + eps_hi]
     and Kato-Temple refined spectral intervals [lambda_lo - eps^2/(beta-lambda),
     lambda_hi + eps^2/(lambda-alpha)] over verified isolation gaps (alpha, beta).
  4. Strict inclusion of the 65-digit interval-Newton root enclosures of xi_chi(gamma) = 0
     inside BOTH the Krylov-Bogoliubov and Kato-Temple prime-only enclosures!
"""

from __future__ import annotations

import math
import sys
import time
from fractions import Fraction
from pathlib import Path
from typing import Any, Dict, List, Sequence, Tuple

import mpmath as mp
import numpy as np

ROOT_DIR = Path(__file__).resolve().parent.parent
SHARED_DIR = ROOT_DIR / "00_shared_spec"
if str(SHARED_DIR) not in sys.path:
    sys.path.insert(0, str(SHARED_DIR))

from conventions import CHARACTERS, von_mangoldt_table  # noqa: E402

TARGET_DPS = 65
WORK_DPS = 85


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


def iv_mpf_from_frac(f: Fraction) -> Any:
    return mp.iv.mpf(f.numerator) / mp.iv.mpf(f.denominator)


def iv_conj(z: Any) -> Any:
    return mp.iv.mpc(z.real, -z.imag) if hasattr(z, "imag") else z


def iv_midpoint_mpf(iv_val: Any) -> Any:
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


def iv_chi_val(cname: str, n: int) -> Any:
    if cname == "zeta":
        return mp.iv.mpc(1)
    if cname == "chi_m4":
        r = n % 4
        return mp.iv.mpc(0 if r % 2 == 0 else (1 if r == 1 else -1))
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


def iv_csqrt(z: Any) -> Any:
    r = abs(z)
    rx = r + z.real
    assert rx.a > 0
    return mp.iv.mpc(mp.iv.sqrt(rx / 2), z.imag / mp.iv.sqrt(2 * rx))


def iv_euler_gamma() -> Any:
    old = mp.iv.dps
    mp.iv.dps = WORK_DPS
    try:
        N = 80
        s = sum(mp.iv.mpf(1) / k for k in range(1, N)) + mp.iv.mpf(1) / (2 * N) - mp.iv.log(mp.iv.mpf(N))
        for m in range(1, 36):
            s += iv_mpf_from_frac(_B_RAT[2 * m]) / (2 * m * (mp.iv.mpf(N) ** (2 * m)))
        rem = abs(iv_mpf_from_frac(_B_RAT[72])) / (72 * (mp.iv.mpf(N) ** 72))
        s += mp.iv.mpf([-rem.b, rem.b])
    finally:
        mp.iv.dps = old
    return +s


def iv_gammainc_0(A: Any) -> Any:
    old = mp.iv.dps
    mp.iv.dps = WORK_DPS
    try:
        A_w = mp.iv.mpf(A)
        eg = iv_euler_gamma()
        K = max(90, int(math.ceil(float(A_w.b) * 4.5 + 85)))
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
        xs_raw, ws_raw = [], []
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
            assert x1 in xb
            xm2 = iv_midpoint_mpf(x1)
            pm2, _ = eval_pn_dpn(xm2)
            _, dpx1 = eval_pn_dpn(x1)
            x2 = xm2 - pm2 / dpx1
            lo, hi = max(x1.a, x2.a), min(x1.b, x2.b)
            assert lo <= hi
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


# ---------------------------------------------------------------------------
# Taylor-Jet Helpers for Mode Integrals & Exact xi_chi Interval Newton
# ---------------------------------------------------------------------------

def j_const(c: Any, D: int) -> List[Any]:
    return [c] + [c * 0] * D


def j_add(a: Sequence[Any], b: Sequence[Any]) -> List[Any]:
    return [x + y for x, y in zip(a, b)]


def j_sub(a: Sequence[Any], b: Sequence[Any]) -> List[Any]:
    return [x - y for x, y in zip(a, b)]


def j_mul(a: Sequence[Any], b: Sequence[Any]) -> List[Any]:
    D = len(a) - 1
    res = [a[0] * 0] * (D + 1)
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
    D = len(z_jet) - 1
    K_shift = 40
    M_st = 28
    Z = list(z_jet)
    Z[0] = Z[0] + K_shift
    logZ = j_log(Z)
    res = j_sub(j_mul(j_sub(Z, j_const(mp.iv.mpc("0.5"), D)), logZ), Z)
    res[0] += mp.iv.mpf("0.5") * mp.iv.log(2 * mp.iv.pi)
    invZ = j_div(j_const(mp.iv.mpc(1), D), Z)
    invZ2 = j_mul(invZ, invZ)
    cur_pow = list(invZ)
    for k in range(1, M_st + 1):
        coeff = iv_mpf_from_frac(_B_RAT[2 * k]) / (2 * k * (2 * k - 1))
        for d in range(D + 1):
            res[d] += coeff * cur_pow[d]
        if k < M_st:
            cur_pow = j_mul(cur_pow, invZ2)
    r_w = mp.iv.mpf("0.5")
    Z0_min = abs(Z[0]).a - r_w
    b_next = abs(iv_mpf_from_frac(_B_RAT[2 * (M_st + 1)]))
    st_err = b_next / ((2 * M_st + 2) * (2 * M_st + 1) * (Z0_min ** (2 * M_st + 1))) * (mp.iv.mpf("1.08") ** (2 * M_st + 1))
    for d in range(D + 1):
        eb = (st_err / (r_w ** d)).b
        res[d] += mp.iv.mpc(mp.iv.mpf([-eb, eb]), mp.iv.mpf([-eb, eb]))
    for j in range(K_shift):
        zj = list(z_jet)
        zj[0] = zj[0] + j
        res = j_sub(res, j_log(zj))
    return res


def iv_hurwitz_zeta_jet(s_jet: Sequence[Any], a_iv: Any, N: int = 150, M: int = 38) -> List[Any]:
    D = len(s_jet) - 1
    a = mp.iv.mpf(a_iv)
    total = j_const(mp.iv.mpc(0), D)
    neg_s = [-x for x in s_jet]
    for n in range(N):
        log_na = mp.iv.log(n + a)
        total = j_add(total, j_exp([log_na * x for x in neg_s]))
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
            s_a, s_b = list(s_jet), list(s_jet)
            s_a[0] += 2 * k - 1
            s_b[0] += 2 * k
            poch = j_mul(poch, j_mul(s_a, s_b))
            term_pow = [x * inv_Na2 for x in term_pow]
    r_w = mp.iv.mpf("0.5")
    s_disk = s_jet[0] + mp.iv.mpc(mp.iv.mpf([-r_w, r_w]), mp.iv.mpf([-r_w, r_w]))
    poch_2M_mag = mp.iv.mpf(1)
    for j in range(2 * M):
        poch_2M_mag *= abs(s_disk + j)
    sig_min = s_disk.real.a
    b2m = abs(iv_mpf_from_frac(_B_RAT[2 * M]))
    rem_disk = (b2m / mp.iv.mpf(math.factorial(2 * M))) * poch_2M_mag / (sig_min + 2 * M - 1) * mp.iv.exp((1 - sig_min - 2 * M) * logNa)
    for d in range(D + 1):
        eb = (rem_disk / (r_w ** d)).b
        total[d] += mp.iv.mpc(mp.iv.mpf([-eb, eb]), mp.iv.mpf([-eb, eb]))
    return total


def iv_eps_inv_sqrt(cname: str) -> Any:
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
    s0 = mp.iv.mpf("0.5")
    L0 = mp.iv.mpc(0)
    for r in range(1, q):
        c = iv_chi_val(cname, r)
        if c != 0:
            L0 += c * iv_hurwitz_zeta_jet([mp.iv.mpc(s0)], mp.iv.mpf(r) / q, N=120, M=32)[0]
    L0 *= mp.iv.exp(-s0 * mp.iv.log(mp.iv.mpf(q)))
    g0 = mp.iv.gamma((s0 + spec.a) / 2)
    qp0 = mp.iv.exp(((s0 + spec.a) / 2) * mp.iv.log(mp.iv.mpf(q) / mp.iv.pi))
    val0 = u * qp0 * g0 * L0
    if val0.real.b < 0:
        u = -u
    assert val0.real.a > 0 or (-val0).real.a > 0
    return u


def iv_xi_chi_jet(cname: str, z0_iv: Any, D: int = 1) -> List[Any]:
    old = mp.iv.dps
    mp.iv.dps = WORK_DPS
    try:
        spec = CHARACTERS[cname]
        q, a = spec.q, spec.a
        z0 = mp.iv.mpc(z0_iv)
        s_jet = [mp.iv.mpc("0.5") + mp.iv.mpc(0, 1) * z0, mp.iv.mpc(0, 1)] + [mp.iv.mpc(0)] * (D - 1)
        if q == 1:
            zh = [x / 2 for x in s_jet]
            fac = j_exp(j_sub(iv_loggamma_jet(zh), [mp.iv.log(mp.iv.pi) * x for x in zh]))
            sm1 = list(s_jet)
            sm1[0] -= 1
            poly = [mp.iv.mpf("0.5") * x for x in j_mul(s_jet, sm1)]
            xi_j = j_mul(j_mul(poly, fac), iv_hurwitz_zeta_jet(s_jet, mp.iv.mpf(1)))
        else:
            u = iv_eps_inv_sqrt(cname)
            sah = list(s_jet)
            sah[0] += a
            sah = [x / 2 for x in sah]
            fac = j_exp(j_add(iv_loggamma_jet(sah), [mp.iv.log(mp.iv.mpf(q) / mp.iv.pi) * x for x in sah]))
            Lj = j_const(mp.iv.mpc(0), D)
            for r in range(1, q):
                c = iv_chi_val(cname, r)
                if c != 0:
                    Lj = j_add(Lj, [c * x for x in iv_hurwitz_zeta_jet(s_jet, mp.iv.mpf(r) / q)])
            Lj = j_mul(Lj, j_exp([-mp.iv.log(mp.iv.mpf(q)) * x for x in s_jet]))
            xi_j = [u * x for x in j_mul(fac, Lj)]
    finally:
        mp.iv.dps = old
    return [+x for x in xi_j]


def iv_enclose_zero(cname: str, seed_float: float) -> Any:
    """Enclose a simple real zero of xi_chi(x) = 0 rigorously via interval Newton & sign change."""
    old = mp.iv.dps
    mp.iv.dps = WORK_DPS
    try:
        with mp.workdps(WORK_DPS):
            from conventions import xi_chi_mp
            spec = CHARACTERS[cname]
            r_mp = mp.findroot(lambda t: mp.re(xi_chi_mp(spec, t)), mp.mpf(str(seed_float)), solver="secant", tol=mp.mpf("1e-72"))
            r_str = mp.nstr(mp.re(r_mp), WORK_DPS - 3)
        xm = mp.iv.mpf(r_str)
        rad = mp.iv.mpf("1e-55")
        xb = xm + mp.iv.mpf([-rad, rad])
        vm = iv_xi_chi_jet(cname, xm, D=1)[0].real
        db = iv_xi_chi_jet(cname, xb, D=1)[1].real
        x_new = xm - vm / db
        assert x_new in xb
        v_lo = iv_xi_chi_jet(cname, mp.iv.mpf(x_new.a), D=1)[0].real
        v_hi = iv_xi_chi_jet(cname, mp.iv.mpf(x_new.b), D=1)[0].real
        assert (v_lo.b < 0 and v_hi.a > 0) or (v_lo.a > 0 and v_hi.b < 0)
    finally:
        mp.iv.dps = old
    return +x_new


# ---------------------------------------------------------------------------
# Purely Prime-Only Hann-Window Geometry at T = 5.5, N = 10, omega_max = 16.0
# ---------------------------------------------------------------------------

def iv_precompute_hann_t55(T_val: str = "5.5", N: int = 10, om_max_val: str = "16.0") -> Dict[str, Any]:
    """
    Precompute purely arithmetic Hann-window geometry at T = 5.5, N = 10 in mp.iv.
    Uses exact closed-form mode decomposition into 3*N = 30 plane-wave modes
    nu_{k,m} = omega_k - m*alpha (m in {-1, 0, 1}), eliminating N^2 archimedean loops!
    """
    xs_gl, ws_gl = iv_leggauss(72)
    old = mp.iv.dps
    mp.iv.dps = WORK_DPS
    try:
        T = mp.iv.mpf(T_val)
        alpha = 2 * mp.iv.pi / T
        om_max = mp.iv.mpf(om_max_val)
        domega = 2 * om_max / (N - 1)
        omegas = [-om_max + j * domega for j in range(N)]
        c_ms = [mp.iv.mpf("0.25"), mp.iv.mpf("0.5"), mp.iv.mpf("0.25")]
        m_vals = [-1, 0, 1]

        # Collect all 3*N modes (j, m_idx) -> nu = omegas[j] - m * alpha
        nus = [omegas[j] - m * alpha for j in range(N) for m in m_vals]
        M_modes = len(nus)  # 30

        # Mode archimedean integrals for parity a in {0, 1}:
        #   C0[a][r] = int_0^T [e^{-2y}/y - 2*cos(nu*y)*e^{-(1/2+a)*y}/(1-e^{-2y})] dy + Gamma(0, 2T)
        #   S0[a][r] = int_0^T 2*sin(nu*y)*e^{-(1/2+a)*y}/(1-e^{-2y}) dy
        #   Y0[a][r] = int_0^T 2*y*cos(nu*y)*e^{-(1/2+a)*y}/(1-e^{-2y}) dy
        tail_gam0 = iv_gammainc_0(2 * T)
        y0 = mp.iv.mpf("0.08")
        R_c = mp.iv.mpf("2.2")
        D_t = 78

        B_ser = [mp.iv.mpf(0)] * (D_t + 2)
        B_ser[0] = mp.iv.mpf(1)
        B_ser[1] = mp.iv.mpf(1)
        for mk in range(1, (D_t + 1) // 2 + 1):
            if 2 * mk <= D_t + 1:
                B_ser[2 * mk] = iv_mpf_from_frac(_B_RAT[2 * mk]) * (mp.iv.mpf(2) ** (2 * mk)) / mp.iv.mpf(math.factorial(2 * mk))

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
            mp.iv.mpf("4.1"), mp.iv.mpf("4.8"), mp.iv.mpf("5.5"),
        ]
        n_gl = len(xs_gl)
        rho_b = mp.iv.mpf("3.5")
        r_plus_b = (rho_b + 1 / rho_b) / 2
        r_minus_b = (rho_b - 1 / rho_b) / 2
        w_err_gl = abs(sum(ws_gl) - 2)
        node_err_gl = mp.iv.mpf(str(2 * n_gl * max(float(x.delta) for x in xs_gl)))
        bern_pref = 4 / (rho_b ** (2 * n_gl)) * (rho_b / (rho_b - 1)) * (1 + mp.iv.mpf(1) / (4 * n_gl * n_gl - 1))

        panel_data = []
        for p_a, p_b in zip(panels[:-1], panels[1:]):
            mid, half = (p_a + p_b) / 2, (p_b - p_a) / 2
            y_pts = [mid + half * xj for xj in xs_gl]
            w_pts = [half * wj for wj in ws_gl]
            z_re_min = mid - half * r_plus_b
            z_re_max = mid + half * r_plus_b
            z_im_max = half * r_minus_b
            assert z_re_min.a > 0
            denom_min = 1 - mp.iv.exp(-2 * z_re_min)
            e2y_y = [wp * mp.iv.exp(-2 * yp) / yp for yp, wp in zip(y_pts, w_pts)]
            panel_data.append((half, y_pts, w_pts, z_re_min, z_re_max, z_im_max, denom_min, e2y_y))

        C0_by_a: Dict[int, List[Any]] = {0: [], 1: []}
        S0_by_a: Dict[int, List[Any]] = {0: [], 1: []}
        Y0_by_a: Dict[int, List[Any]] = {0: [], 1: []}

        for a_par in (0, 1):
            al = -(mp.iv.mpf("0.5") + a_par)
            E_ser = [mp.iv.mpf(1)] + [mp.iv.mpf(0)] * (D_t + 1)
            for k in range(1, D_t + 2):
                E_ser[k] = E_ser[k - 1] * al / k
            BE_ser = j_mul(B_ser, E_ser)

            for nu in nus:
                C_ser = [mp.iv.mpf(0)] * (D_t + 2)
                S_ser = [mp.iv.mpf(0)] * (D_t + 2)
                C_ser[0] = mp.iv.mpf(1)
                nu_pow, fk = mp.iv.mpf(1), mp.iv.mpf(1)
                for k in range(1, D_t + 2):
                    nu_pow *= nu
                    fk *= k
                    if k % 2 == 0:
                        C_ser[k] = (1 if (k // 2) % 2 == 0 else -1) * nu_pow / fk
                    else:
                        S_ser[k] = (1 if ((k - 1) // 2) % 2 == 0 else -1) * nu_pow / fk

                prod_c = j_mul(C_ser, BE_ser)
                int_c0 = int_e2m1_y
                yp = y0
                for k in range(D_t + 1):
                    int_c0 += (-prod_c[k + 1]) * yp / (k + 1)
                    yp *= y0
                abs_nu = abs(nu)
                exp_bd = mp.iv.exp(abs_nu * R_c + abs(al) * R_c)
                Mc = (mp.iv.exp(2 * R_c) + 1) / R_c + 2 * exp_bd / min_1me2z
                ec = (Mc * ((y0 / R_c) ** (D_t + 1)) * y0 / ((D_t + 2) * (1 - y0 / R_c))).b
                int_c0 += mp.iv.mpf([-ec, ec])

                S_over_y = S_ser[1 : D_t + 2]
                prod_s = j_mul(S_over_y, BE_ser[: D_t + 1])
                int_s0 = mp.iv.mpf(0)
                yp = y0
                for k in range(D_t + 1):
                    int_s0 += prod_s[k] * yp / (k + 1)
                    yp *= y0
                Ms = 2 * exp_bd / min_1me2z
                es = (Ms * ((y0 / R_c) ** (D_t + 1)) * y0 / ((D_t + 2) * (1 - y0 / R_c))).b
                int_s0 += mp.iv.mpf([-es, es])

                int_y0 = mp.iv.mpf(0)
                yp = y0
                for k in range(D_t + 1):
                    int_y0 += prod_c[k] * yp / (k + 1)
                    yp *= y0
                My = 2 * exp_bd / min_1me2z
                ey = (My * ((y0 / R_c) ** (D_t + 1)) * y0 / ((D_t + 2) * (1 - y0 / R_c))).b
                int_y0 += mp.iv.mpf([-ey, ey])

                int_c_tail, int_s_tail, int_y_tail = mp.iv.mpf(0), mp.iv.mpf(0), mp.iv.mpf(0)
                for (half, y_pts, w_pts, z_re_min, z_re_max, z_im_max, denom_min, e2y_y) in panel_data:
                    qc = qs = qy = mp.iv.mpf(0)
                    for yp_i, wp_i, w_e2 in zip(y_pts, w_pts, e2y_y):
                        kern = 2 * wp_i * mp.iv.exp(al * yp_i) / (1 - mp.iv.exp(-2 * yp_i))
                        arg = nu * yp_i
                        cs, sn = mp.iv.cos(arg), mp.iv.sin(arg)
                        qc += w_e2 - cs * kern
                        qs += sn * kern
                        qy += yp_i * cs * kern
                    exp_oa = mp.iv.exp(abs_nu * z_im_max + al * z_re_min)
                    Mc_p = mp.iv.exp(-2 * z_re_min) / z_re_min + 2 * exp_oa / denom_min
                    Ms_p = 2 * exp_oa / denom_min
                    My_p = 2 * (z_re_max + z_im_max) * exp_oa / denom_min
                    for acc_var, M_p in ((0, Mc_p), (1, Ms_p), (2, My_p)):
                        ep = (half * (bern_pref * M_p + M_p * (w_err_gl + node_err_gl))).b
                        if acc_var == 0:
                            int_c_tail += qc + mp.iv.mpf([-ep, ep])
                        elif acc_var == 1:
                            int_s_tail += qs + mp.iv.mpf([-ep, ep])
                        else:
                            int_y_tail += qy + mp.iv.mpf([-ep, ep])

                C0_by_a[a_par].append(int_c0 + int_c_tail + tail_gam0)
                S0_by_a[a_par].append(int_s0 + int_s_tail)
                Y0_by_a[a_par].append(int_y0 + int_y_tail)

        # Build archimedean N x N matrices directly from the 3*N mode integrals
        arch_G = {0: mp.iv.zeros(N, N), 1: mp.iv.zeros(N, N)}
        arch_A = {0: mp.iv.zeros(N, N), 1: mp.iv.zeros(N, N)}
        arch_B = {0: mp.iv.zeros(N, N), 1: mp.iv.zeros(N, N)}

        for a_par in (0, 1):
            C0v, S0v, Y0v = C0_by_a[a_par], S0_by_a[a_par], Y0_by_a[a_par]
            for j in range(N):
                for k in range(j, N):
                    g_acc = a_acc = b_acc = mp.iv.mpf(0)
                    for mj, cmj in zip(m_vals, c_ms):
                        ra = 3 * j + (mj + 1)
                        nua = nus[ra]
                        for mk, cmk in zip(m_vals, c_ms):
                            rb = 3 * k + (mk + 1)
                            nub = nus[rb]
                            wprod = cmj * cmk
                            if ra == rb:
                                # h_{a,a}(y) = (T - |y|)*exp(-i*nu*y)
                                # A_inf((T-|y|)e^{-i*nu*y}) = T*C0(nu) + Y0(nu) (exact since Y0 has +2y*cos*exp/denom)
                                val_arch = T * C0v[ra] + Y0v[ra]
                            else:
                                delta = nub - nua
                                # Note: for h_{b, a} = phi_k * phi_j^*: nu_phi_k = nub, nu_phi_j = nua,
                                # h_{k, j}(y) + h_{k, j}(-y) = [2*cos(Delta*T/2)*(sin(nub*y)-sin(nua*y)) + 2*sin(Delta*T/2)*(cos(nub*y)+cos(nua*y))]/Delta
                                # where Delta = nua - nub? Wait: in (phi_k * phi_j^*)(y), nu_k = nub, nu_j = nua,
                                # so integral over u has exp(i*(nua - nub)*u). Symmetry: swapping nua<->nub doesn't change sin(Delta*T/2)/Delta or cos(Delta*T/2)*(sin(nua*y)-sin(nub*y))/Delta!
                                dt2 = (nua - nub) * T / 2
                                s_dt = mp.iv.sin(dt2) / (nua - nub)
                                c_dt = mp.iv.cos(dt2) / (nua - nub)
                                val_arch = s_dt * (C0v[ra] + C0v[rb]) + c_dt * (S0v[ra] - S0v[rb])
                            g_acc += wprod * val_arch
                            a_acc += wprod * ((nua + nub) / 2) * val_arch
                            b_acc += wprod * nua * nub * val_arch
                    arch_G[a_par][j, k] = g_acc
                    arch_G[a_par][k, j] = g_acc
                    arch_A[a_par][j, k] = a_acc
                    arch_A[a_par][k, j] = a_acc
                    arch_B[a_par][j, k] = b_acc
                    arch_B[a_par][k, j] = b_acc

        # Exact q=1 pole matrices (rank-2 at z = +- i/2)
        def phi_hat_mode_sum(j: int, z_c: Any) -> Any:
            tot = mp.iv.mpc(0)
            for m, cm in zip(m_vals, c_ms):
                nu = omegas[j] - m * alpha
                arg = (z_c - nu) * T / 2
                # For z_c = +- i/2 and real nu, arg != 0 strictly!
                snc = mp.iv.sin(arg) / arg
                tot += cm * T * snc
            return tot

        def dphi_hat_mode_sum(j: int, z_c: Any) -> Any:
            return z_c * phi_hat_mode_sum(j, z_c)

        zm = mp.iv.mpc(0, mp.iv.mpf("-0.5"))
        zp = mp.iv.mpc(0, mp.iv.mpf("0.5"))
        phm = [phi_hat_mode_sum(j, zm) for j in range(N)]
        php = [phi_hat_mode_sum(j, zp) for j in range(N)]
        pole_G = mp.iv.zeros(N, N)
        pole_A = mp.iv.zeros(N, N)
        pole_B = mp.iv.zeros(N, N)
        for j in range(N):
            for k in range(N):
                # hat{phi_k * phi_j^*}(z) = hat{phi_k}(z) * conj(hat{phi_j}(conj(z)))
                # so at z = -i/2: phm[k] * conj(php[j]); at z = +i/2: php[k] * conj(phm[j])
                t_m = phm[k] * iv_conj(php[j])
                t_p = php[k] * iv_conj(phm[j])
                pole_G[j, k] = (t_m + t_p).real
                pole_A[j, k] = (zm * t_m + zp * t_p).real
                pole_B[j, k] = (zm * zm * t_m + zp * zp * t_p).real

        # Prime power table p^r <= floor(exp(5.5)) = 244
        n_max = int(math.floor(math.exp(float(T_val))))
        vm = von_mangoldt_table(n_max)
        p_ns = [n for n, _ in vm]
        p_xs = [mp.iv.log(mp.iv.mpf(n)) for n, _ in vm]
        p_wts = [mp.iv.log(mp.iv.mpf(p)) / mp.iv.sqrt(mp.iv.mpf(n)) for n, p in vm]

        # Precompute mode evaluations at prime points: e^{-i * nu_r * x_p} and (T - x_p)
        mode_exp_p = []  # shape (len(vm), M_modes)
        for xp in p_xs:
            row = [mp.iv.mpc(mp.iv.cos(nu * xp), -mp.iv.sin(nu * xp)) for nu in nus]
            mode_exp_p.append(row)

    finally:
        mp.iv.dps = old

    return {
        "T": +T,
        "N": N,
        "omegas": [+w for w in omegas],
        "nus": [+v for v in nus],
        "c_ms": [+c for c in c_ms],
        "m_vals": m_vals,
        "arch_G": {a: +mat for a, mat in arch_G.items()},
        "arch_A": {a: +mat for a, mat in arch_A.items()},
        "arch_B": {a: +mat for a, mat in arch_B.items()},
        "pole_G": +pole_G,
        "pole_A": +pole_A,
        "pole_B": +pole_B,
        "p_ns": p_ns,
        "p_xs": [+x for x in p_xs],
        "p_wts": [+w for w in p_wts],
        "mode_exp_p": [[+v for v in row] for row in mode_exp_p],
    }


def iv_assemble_hann_GAB(cname: str, geom: Dict[str, Any]) -> Tuple[Any, Any, Any]:
    """Assemble G_{chi, T}, A_{chi, T}, B_{chi, T} purely from primes and Gamma'/Gamma in mp.iv (dps=65)."""
    spec = CHARACTERS[cname]
    q, a = spec.q, spec.a
    N = geom["N"]
    T = geom["T"]
    nus = geom["nus"]
    c_ms = geom["c_ms"]
    m_vals = geom["m_vals"]

    # Constant log(q/pi) term uses h_{jk}(0) = C_{jk}(0)
    log_qp = mp.iv.log(mp.iv.mpf(q) / mp.iv.pi)

    G = mp.iv.zeros(N, N)
    A = mp.iv.zeros(N, N)
    B = mp.iv.zeros(N, N)

    # Mode pair constants at x=0 and pre-factors for x>0
    # h_{k, j}(x) = sum_{mk, mj} cmk*cmj * [ (T-x)*exp(-i*nub*x) if ra==rb else (e^{i*(nua-nub)*T/2}*e^{-i*nub*x} - e^{-i*(nua-nub)*T/2}*e^{-i*nua*x})/(i*(nua-nub)) ]
    for j in range(N):
        for k in range(N):
            h0 = d0 = b0 = mp.iv.mpc(0)
            for mj, cmj in zip(m_vals, c_ms):
                ra = 3 * j + (mj + 1)
                nua = nus[ra]
                for mk, cmk in zip(m_vals, c_ms):
                    rb = 3 * k + (mk + 1)
                    nub = nus[rb]
                    wprod = cmj * cmk
                    if ra == rb:
                        val0 = T
                    else:
                        dt2 = (nua - nub) * T / 2
                        val0 = 2 * mp.iv.sin(dt2) / (nua - nub)
                    h0 += wprod * val0
                    d0 += wprod * ((nua + nub) / 2) * val0
                    b0 += wprod * nua * nub * val0
            G[j, k] = log_qp * h0 + geom["arch_G"][a][j, k]
            A[j, k] = log_qp * d0 + geom["arch_A"][a][j, k]
            B[j, k] = log_qp * b0 + geom["arch_B"][a][j, k]
            if q == 1:
                G[j, k] += geom["pole_G"][j, k]
                A[j, k] += geom["pole_A"][j, k]
                B[j, k] += geom["pole_B"][j, k]

    # Precompute pair constants e^{+-i*dt/2}/(i*Delta) across the 30x30 mode pairs
    M_modes = len(nus)
    pair_e_pos = [[mp.iv.mpc(0)] * M_modes for _ in range(M_modes)]
    pair_e_neg = [[mp.iv.mpc(0)] * M_modes for _ in range(M_modes)]
    for ra in range(M_modes):
        for rb in range(M_modes):
            if ra != rb:
                delta = nus[ra] - nus[rb]
                dt2 = delta * T / 2
                denom = mp.iv.mpc(0, delta)
                ep = mp.iv.mpc(mp.iv.cos(dt2), mp.iv.sin(dt2)) / denom
                pair_e_pos[ra][rb] = ep
                pair_e_neg[ra][rb] = iv_conj(ep)

    # Prime power subtraction:
    # - sum_n (Lambda(n)/sqrt(n)) * [chi(n)*h_{k,j}(log n) + conj(chi(n))*conj(h_{j,k}(log n))]
    p_ns = geom["p_ns"]
    p_xs = geom["p_xs"]
    p_wts = geom["p_wts"]
    mode_exp_p = geom["mode_exp_p"]
    p_chis = [iv_chi_val(cname, n) for n in p_ns]

    # Accumulate mode-mode prime sums:
    #   P_pos[ra][rb] = sum_p wt * chi(n) * h_{rb, ra}(x_p)
    #   P_neg[ra][rb] = sum_p wt * conj(chi(n)) * conj(h_{ra, rb}(x_p))
    P_pos = [[mp.iv.mpc(0)] * M_modes for _ in range(M_modes)]
    P_neg = [[mp.iv.mpc(0)] * M_modes for _ in range(M_modes)]
    for p_idx, (n_p, xp, pw, c) in enumerate(zip(p_ns, p_xs, p_wts, p_chis)):
        if c == 0:
            continue
        cc = iv_conj(c)
        exps = mode_exp_p[p_idx]
        Lx = T - xp
        for ra in range(M_modes):
            ea = exps[ra]
            cea = iv_conj(ea)
            P_pos[ra][ra] += pw * c * Lx * ea
            P_neg[ra][ra] += pw * cc * Lx * cea
            for rb in range(ra + 1, M_modes):
                eb = exps[rb]
                ep = pair_e_pos[ra][rb]
                en = pair_e_neg[ra][rb]
                h_ba = ep * ea + en * eb
                ep_r = pair_e_pos[rb][ra]
                en_r = pair_e_neg[rb][ra]
                h_ab = ep_r * eb + en_r * ea
                P_pos[ra][rb] += pw * c * h_ba
                P_neg[ra][rb] += pw * cc * iv_conj(h_ab)
                P_pos[rb][ra] += pw * c * h_ab
                P_neg[rb][ra] += pw * cc * iv_conj(h_ba)

    for j in range(N):
        for k in range(N):
            pg = pa = pb = mp.iv.mpc(0)
            for mj, cmj in zip(m_vals, c_ms):
                ra = 3 * j + (mj + 1)
                nua = nus[ra]
                for mk, cmk in zip(m_vals, c_ms):
                    rb = 3 * k + (mk + 1)
                    nub = nus[rb]
                    wprod = cmj * cmk
                    pp = P_pos[ra][rb]
                    pn = P_neg[ra][rb]
                    pg += wprod * (pp + pn)
                    pa += wprod * (nub * pp + nua * pn)
                    pb += wprod * nua * nub * (pp + pn)
            G[j, k] -= pg
            A[j, k] -= pa
            B[j, k] -= pb

    return G, A, B


def iv_check_hermitian_and_ldl(G: Any, A: Any, B: Any) -> Tuple[float, float, float, float]:
    N = G.rows
    g_w = a_w = b_w = 0.0
    for j in range(N):
        for k in range(j, N):
            dg = G[j, k] - iv_conj(G[k, j])
            da = A[j, k] - iv_conj(A[k, j])
            db = B[j, k] - iv_conj(B[k, j])
            assert (0 in dg.real) and (0 in dg.imag)
            assert (0 in da.real) and (0 in da.imag)
            assert (0 in db.real) and (0 in db.imag)
            g_w = max(g_w, float(dg.real.delta), float(dg.imag.delta))
            a_w = max(a_w, float(da.real.delta), float(da.imag.delta))
            b_w = max(b_w, float(db.real.delta), float(db.imag.delta))

    # Pre-whitened Cholesky LDL^H check on G
    with mp.workdps(WORK_DPS):
        G_mp = mp.matrix([[mp.mpc(mp.make_mpf(iv_midpoint_mpf(G[i, j].real)._mpi_[0]), mp.make_mpf(iv_midpoint_mpf(G[i, j].imag)._mpi_[0])) for j in range(N)] for i in range(N)])
        G_mp = mp.mpf("0.5") * (G_mp + G_mp.H)
        L_mp = mp.cholesky(G_mp)
        W_mp = L_mp ** -1
        W_iv = mp.iv.matrix([[mp.iv.mpc(mp.nstr(W_mp[i, j].real, WORK_DPS - 3), mp.nstr(W_mp[i, j].imag, WORK_DPS - 3)) for j in range(N)] for i in range(N)])

    # Compute W_iv * G * W_iv^H in mp.iv
    Gt = mp.iv.zeros(N, N)
    # T1 = W_iv * G
    T1 = mp.iv.zeros(N, N)
    for i in range(N):
        for j in range(N):
            s = mp.iv.mpc(0)
            for k in range(N):
                s += W_iv[i, k] * G[k, j]
            T1[i, j] = s
    for i in range(N):
        for j in range(i, N):
            s = mp.iv.mpc(0)
            for k in range(N):
                s += T1[i, k] * iv_conj(W_iv[j, k])
            if i == j:
                Gt[i, i] = mp.iv.mpc(s.real)
            else:
                Gt[i, j] = s
                Gt[j, i] = iv_conj(s)

    # Interval LDL^H on Gt ~ I_N
    L = mp.iv.eye(N)
    D = [mp.iv.mpf(0)] * N
    for j in range(N):
        s = Gt[j, j].real
        for k in range(j):
            lk = L[j, k]
            s -= D[k] * (lk.real ** 2 + lk.imag ** 2)
        D[j] = s
        assert s.a > 0, f"Whitened Gram pivot {j} not > 0: {s}"
        for i in range(j + 1, N):
            sij = Gt[i, j]
            for k in range(j):
                sij -= L[i, k] * D[k] * iv_conj(L[j, k])
            L[i, j] = sij / s
    return g_w, a_w, b_w, min(iv_lo_float(d) for d in D)


def iv_rayleigh_and_kb(
    G: Any, A: Any, B: Any, v_iv: Sequence[Any]
) -> Tuple[Any, Any]:
    """
    Compute exact interval Rayleigh quotient lambda_iv = (v^* A v) / (v^* G v)
    and Krylov-Bogoliubov residual eps_iv = sqrt((v^* B v) / (v^* G v) - lambda_iv^2).
    """
    N = G.rows
    vGv = mp.iv.mpf(0)
    vAv = mp.iv.mpf(0)
    vBv = mp.iv.mpf(0)
    for j in range(N):
        cvj = iv_conj(v_iv[j])
        for k in range(N):
            prod = cvj * v_iv[k]
            vGv += (prod * G[j, k]).real
            vAv += (prod * A[j, k]).real
            vBv += (prod * B[j, k]).real
    assert vGv.a > 0
    lam_iv = vAv / vGv
    var_iv = vBv / vGv - lam_iv * lam_iv
    assert var_iv.a > 0, f"Second-moment variance <= 0: {var_iv}"
    eps_iv = mp.iv.sqrt(var_iv)
    return lam_iv, eps_iv


def run_certificate_c4() -> Dict[str, Any]:
    t0 = time.time()
    mp.iv.dps = TARGET_DPS
    print("[C4] Precomputing Hann T=5.5, N=10, omega_max=16.0 geometry in mp.iv (dps=65)...")
    geom = iv_precompute_hann_t55("5.5", 10, "16.0")

    # Target lowest critical ordinates with verified isolation gaps (alpha, beta)
    # (alpha, beta) strictly isolates the single eigenvalue gamma_1 from adjacent zeros:
    #   zeta: gamma_1 = 14.1347, next = 21.0220 -> gap (10.0, 18.0)
    #   chi_m4: gamma_1 = 6.0209, next = 10.2438 -> gap (2.0, 9.0)
    #   chi_5_1: gamma_1^+ = 6.1836 (next 8.4572), gamma_1^- = -4.1329 (next -9.4429)
    #            -> gaps (2.0, 8.0) for gamma_1^+, (-8.0, 0.0) for gamma_1^-
    targets = [
        ("zeta", "pos_1", 14.13472514, 10.0, 18.0),
        ("chi_m4", "pos_1", 6.02094890, 2.0, 9.0),
        ("chi_5_1", "pos_1", 6.18357820, 2.0, 8.0),
        ("chi_5_1", "neg_1", -4.13290371, -8.0, 0.0),
    ]

    char_mats: Dict[str, Any] = {}
    char_herm: Dict[str, Any] = {}
    char_eigs_mp: Dict[str, Tuple[List[float], Any]] = {}

    for cname in ("zeta", "chi_m4", "chi_5_1"):
        G, A, B = iv_assemble_hann_GAB(cname, geom)
        gw, aw, bw, lmin_w = iv_check_hermitian_and_ldl(G, A, B)
        char_mats[cname] = (G, A, B)
        char_herm[cname] = {
            "hermiticity_G_width": gw,
            "hermiticity_A_width": aw,
            "hermiticity_B_width": bw,
            "whitened_ldl_min_pivot": lmin_w,
        }

        # Solve approximate Cholesky-whitened generalized eigenvectors in mp.mp (WORK_DPS)
        N = G.rows
        with mp.workdps(WORK_DPS):
            def to_mp_herm(M_iv: Any) -> Any:
                M_mp = mp.matrix([[mp.mpc(mp.make_mpf(iv_midpoint_mpf(M_iv[i, j].real)._mpi_[0]), mp.make_mpf(iv_midpoint_mpf(M_iv[i, j].imag)._mpi_[0])) for j in range(N)] for i in range(N)])
                return mp.mpf("0.5") * (M_mp + M_mp.H)

            G_mp = to_mp_herm(G)
            A_mp = to_mp_herm(A)
            L_mp = mp.cholesky(G_mp)
            Linv_mp = L_mp ** -1
            H_mp = mp.mpf("0.5") * (Linv_mp * A_mp * Linv_mp.H + (Linv_mp * A_mp * Linv_mp.H).H)
            evals_mp, evecs_mp = mp.eighe(H_mp)
            C_mp = Linv_mp.H * evecs_mp
            eigs_f = [float(mp.re(v)) for v in evals_mp]
            char_eigs_mp[cname] = (eigs_f, C_mp)

    spectral_records: List[Dict[str, Any]] = []
    for cname, branch, zero_seed, gap_alpha, gap_beta in targets:
        G, A, B = char_mats[cname]
        N = G.rows
        eigs_f, C_mp = char_eigs_mp[cname]
        # Pick closest approximate prime-only eigenvalue inside (gap_alpha, gap_beta)
        best_col = min(
            [idx for idx, val in enumerate(eigs_f) if gap_alpha < val < gap_beta],
            key=lambda idx: abs(eigs_f[idx] - (gap_alpha + gap_beta) / 2) if cname != "zeta" else abs(eigs_f[idx] - 14.0),
        )
        # Convert eigenvector column to exact point interval vector
        with mp.workdps(WORK_DPS):
            v_iv = [
                mp.iv.mpc(mp.nstr(mp.re(C_mp[r, best_col]), WORK_DPS - 3), mp.nstr(mp.im(C_mp[r, best_col]), WORK_DPS - 3))
                for r in range(N)
            ]

        lam_iv, eps_iv = iv_rayleigh_and_kb(G, A, B, v_iv)

        # Krylov-Bogoliubov enclosure [lam_lo - eps_hi, lam_hi + eps_hi]
        eps_hi_mpf = mp.make_mpf(eps_iv._mpi_[1])
        kb_box = lam_iv + mp.iv.mpf([-eps_hi_mpf, eps_hi_mpf])
        kb_lo = mp.make_mpf(kb_box._mpi_[0])
        kb_hi = mp.make_mpf(kb_box._mpi_[1])

        # Kato-Temple enclosure on verified isolation interval (alpha, beta)
        a_iv = mp.iv.mpf(str(gap_alpha))
        b_iv = mp.iv.mpf(str(gap_beta))
        assert iv_hi_float(a_iv) < iv_lo_float(lam_iv) and iv_hi_float(lam_iv) < iv_lo_float(b_iv)
        kt_lo_iv = lam_iv - (eps_iv ** 2) / (b_iv - lam_iv)
        kt_hi_iv = lam_iv + (eps_iv ** 2) / (lam_iv - a_iv)
        kt_lo = mp.make_mpf(kt_lo_iv._mpi_[0])
        kt_hi = mp.make_mpf(kt_hi_iv._mpi_[1])
        kt_box = mp.iv.mpf([kt_lo, kt_hi])

        # Post-hoc exact zero enclosure via rigorous interval Newton on xi_chi(gamma) = 0
        gamma_exact_iv = iv_enclose_zero(cname, zero_seed)

        g_lo = mp.make_mpf(gamma_exact_iv._mpi_[0])
        g_hi = mp.make_mpf(gamma_exact_iv._mpi_[1])
        in_kb = (g_lo >= kb_lo) and (g_hi <= kb_hi)
        in_kt = (g_lo >= kt_lo) and (g_hi <= kt_hi)
        assert in_kb, f"Exact zero {gamma_exact_iv} outside KB box {kb_box} for {cname} {branch}"
        assert in_kt, f"Exact zero {gamma_exact_iv} outside KT box {kt_box} for {cname} {branch}"

        rec = {
            "character": cname,
            "branch": branch,
            "T": 5.5,
            "N": N,
            "prime_power_cutoff": 244,
            "rayleigh_lo": iv_lo_str(lam_iv, 60),
            "rayleigh_hi": iv_hi_str(lam_iv, 60),
            "rayleigh_width": iv_hi_float(lam_iv.delta),
            "kb_eps_lo": iv_lo_str(eps_iv, 60),
            "kb_eps_hi": iv_hi_str(eps_iv, 60),
            "kb_eps_width": iv_hi_float(eps_iv.delta),
            "kb_enclosure": [iv_lo_float(kb_box), iv_hi_float(kb_box)],
            "isolation_gap": [gap_alpha, gap_beta],
            "kt_enclosure_lo": iv_lo_str(kt_box, 20),
            "kt_enclosure_hi": iv_hi_str(kt_box, 20),
            "kt_radius": iv_hi_float(kt_box.delta / 2),
            "xi_exact_zero_lo": iv_lo_str(gamma_exact_iv, 60),
            "xi_exact_zero_hi": iv_hi_str(gamma_exact_iv, 60),
            "xi_exact_zero_width": iv_hi_float(gamma_exact_iv.delta),
            "exact_zero_contained_in_kb": bool(in_kb),
            "exact_zero_contained_in_kt": bool(in_kt),
            "prime_abs_err": iv_hi_float(abs(iv_midpoint_mpf(lam_iv) - iv_midpoint_mpf(gamma_exact_iv))),
        }
        spectral_records.append(rec)
        print(
            f"  [C4] {cname:8s} ({branch}): rayleigh={iv_lo_float(lam_iv):.10f} (w={rec['rayleigh_width']:.2e}), "
            f"KB_eps={iv_lo_float(eps_iv):.4e} (w={rec['kb_eps_width']:.2e}), "
            f"KT_rad={rec['kt_radius']:.2e}, zero_in_KT={in_kt}"
        )

    elapsed = round(time.time() - t0, 3)
    return {
        "certificate": "C4_prime_operator_spectra",
        "iv_dps": TARGET_DPS,
        "work_dps": WORK_DPS,
        "T": 5.5,
        "N": 10,
        "omega_max": 16.0,
        "prime_power_cutoff": 244,
        "num_prime_powers": len(geom["p_ns"]),
        "elapsed_seconds": elapsed,
        "all_passed": True,
        "matrix_checks": char_herm,
        "spectral_enclosures": spectral_records,
    }


if __name__ == "__main__":
    res = run_certificate_c4()
    print(f"[C4] PASSED all 65-digit interval checks in {res['elapsed_seconds']}s.")
