#!/usr/bin/env python3
"""
12_computer_certificates/cert_01_weil_cholesky.py

50+ Digit Interval Certificate 01: Prime-Only Weil Gram Positivity (kappa_- = 0).

Constructs purely prime-only interval Weil Gram matrices G_{chi, T} at
mpmath.iv.dps = 65 on the C^2_c([-T/2, T/2]) cosine-tapered Legendre basis
(N = 8) at T = 4.0 (p^r <= 54) and T = 5.5 (p^r <= 244) across all 5 primary
primitive characters:
  zeta, chi_m3, chi_m4, chi_5_1, chi_7_1.

Certifies via rigorous complex Hermitian LDL* factorization:
  - Hermiticity residuals G_{jk} - conj(G_{kj}) enclose 0,
  - Every LDL* pivot satisfies inf(D_{ii}) > 0 with >50 certified digits,
  - Reconstruction residual L D L* - H encloses 0,
  - Certified enclosures of lambda_min(G) > 0, lambda_max(G), and cond(G).

ANTI-CIRCULARITY:
  Zero calls to zetazero, find_l_zeros, or any L-function / xi_chi routine
  appear anywhere in this module. Only prime powers p^r <= exp(T), chi(p^r),
  and the archimedean digamma/x-space functional A_inf (with Gamma(0, 2T) tail)
  are used.
"""

from __future__ import annotations

import json
import math
import sys
import time
from pathlib import Path
from typing import Any, Dict, List, Sequence, Tuple

import mpmath as mp

MODULE_DIR = Path(__file__).resolve().parent
ROOT_DIR = MODULE_DIR.parent
SHARED_DIR = ROOT_DIR / "00_shared_spec"
for _p in (str(SHARED_DIR), str(MODULE_DIR)):
    if _p not in sys.path:
        sys.path.insert(0, _p)

from conventions import CHARACTERS, CharacterSpec, von_mangoldt_table  # noqa: E402
import iv_hp_core as core  # noqa: E402

mp.iv.dps = core.IV_DPS

TARGET_CHARACTERS: Tuple[str, ...] = ("zeta", "chi_m3", "chi_m4", "chi_5_1", "chi_7_1")
T_VALUES: Tuple[str, ...] = ("4.0", "5.5")
BASIS_N = 8
N_CONV = 54
N_ARCH = 60
N_MAC_QUAD = 64
M_MAC_DEG = 52
N_POLE = 54
GRAM_ASSEMBLY_IV_DPS = 82


# =============================================================================
# 1. RIGOROUS CAUCHY-BOUNDED BASIS EVALUATION & CONVOLUTION QUADRATURE
# =============================================================================


def _legendre_abs_bound(d_max: int, Z: core.IvReal) -> List[core.IvReal]:
    """
    Monotone polynomial bound Q_d(Z) >= sup_{|z| <= Z} |P_d(z)| for d = 0..d_max
    via triangle inequality on the 3-term Legendre recurrence.
    """
    Q = [mp.iv.mpf(1)]
    if d_max >= 1:
        Q.append(Z)
    for k in range(1, d_max):
        qk1 = (mp.iv.mpf(2 * k + 1) * Z * Q[k] + mp.iv.mpf(k) * Q[k - 1]) / mp.iv.mpf(k + 1)
        Q.append(qk1)
    return Q


def _eval_cosine_legendre_vals_iv(
    u: core.IvReal,
    N: int,
    c_norms: Sequence[core.IvReal],
) -> List[core.IvReal]:
    """Evaluate phi_j(x) = sqrt((2j+1)/2) * cos^3(pi*u/2) * P_j(u) at u in [-1, 1]."""
    if u.b <= -1 or u.a >= 1:
        return [mp.iv.mpf(0)] * N
    P: List[core.IvReal] = [mp.iv.mpf(1)]
    if N > 1:
        P.append(u)
    for n in range(1, N - 1):
        P.append((mp.iv.mpf(2 * n + 1) * u * P[n] - mp.iv.mpf(n) * P[n - 1]) / mp.iv.mpf(n + 1))
    w = mp.iv.cos(mp.iv.pi * u / mp.iv.mpf(2)) ** 3
    return [c_norms[j] * w * P[j] for j in range(N)]


def _conv_cauchy_bounds(
    N: int,
    c_norms: Sequence[core.IvReal],
    R_u: core.IvReal,
) -> List[List[core.IvReal]]:
    """
    Compute M_{jk}(R_u) >= sup_{dist(u, [-1, 1]) <= R_u} |phi_j(m + r*u) phi_k(m + r*u - x)|
    uniformly for all x in [0, T].
    """
    Z = mp.iv.mpf(1) + mp.iv.sqrt(mp.iv.mpf(2)) * R_u
    Q = _legendre_abs_bound(N - 1, Z)
    c6 = core.iv_cosh(mp.iv.pi * R_u / mp.iv.mpf(2)) ** 6
    M = [[mp.iv.mpf(0)] * N for _ in range(N)]
    for j in range(N):
        for k in range(j, N):
            val = c_norms[j] * c_norms[k] * c6 * Q[j] * Q[k]
            M[j][k] = val
            M[k][j] = val
    return M


def _compute_conv_upper_iv(
    x_val: core.IvReal,
    N: int,
    half_T: core.IvReal,
    c_norms: Sequence[core.IvReal],
    xg_conv: Sequence[core.IvReal],
    wg_conv: Sequence[core.IvReal],
    M_conv: Sequence[Sequence[core.IvReal]],
    R_u_conv: core.IvReal,
    even_only: bool = False,
) -> List[List[core.IvReal]]:
    """
    Rigorous interval enclosure of C_{jk}(x) = (phi_j * phi_k^*)(x) for x >= 0,
    with C_{kj}(x) = (-1)^{j+k} C_{jk}(x) and explicit Cauchy quadrature remainder.
    """
    C = [[mp.iv.mpf(0)] * N for _ in range(N)]
    a_int = -half_T + x_val
    b_int = half_T
    if core.iv_lt(b_int, a_int) or (b_int.a <= a_int.b and b_int.b <= a_int.a):
        return C
    mid = (a_int + b_int) / mp.iv.mpf(2)
    rad = (b_int - a_int) / mp.iv.mpf(2)
    if not core.iv_pos(rad):
        return C

    for xi, wi in zip(xg_conv, wg_conv):
        y = mid + rad * xi
        wq = rad * wi
        v1 = _eval_cosine_legendre_vals_iv(y / half_T, N, c_norms)
        v2 = _eval_cosine_legendre_vals_iv((y - x_val) / half_T, N, c_norms)
        for j in range(N):
            wj = wq * v1[j]
            row_C = C[j]
            k_start = j if not even_only else j
            k_step = 2 if even_only else 1
            for k in range(k_start, N, k_step):
                row_C[k] = row_C[k] + wj * v2[k]

    # Attach Cauchy remainder bound and populate lower triangle via parity symmetry
    for j in range(N):
        k_step = 2 if even_only else 1
        for k in range(j, N, k_step):
            err_ub = core.iv_gl_error_bound(len(xg_conv), rad, R_u_conv, M_conv[j][k]).b
            C[j][k] = C[j][k] + mp.iv.mpf([-err_ub, err_ub])
            if k > j:
                C[k][j] = C[j][k] if (j + k) % 2 == 0 else -C[j][k]
    return C


# =============================================================================
# 2. RIGOROUS MACLAURIN SERIES OF g_{jk}(y) = 2*C_{jk}(y) ON [0, y0]
# =============================================================================


def _poly_mul_trunc(A: Sequence[core.IvReal], B: Sequence[core.IvReal], deg: int) -> List[core.IvReal]:
    out = [mp.iv.mpf(0)] * (deg + 1)
    la = min(len(A), deg + 1)
    lb = min(len(B), deg + 1)
    for i in range(la):
        ai = A[i]
        if ai.a == 0 and ai.b == 0:
            continue
        lim = min(lb, deg + 1 - i)
        for j in range(lim):
            out[i + j] = out[i + j] + ai * B[j]
    return out


def _cos_linear_poly(alpha: core.IvReal, beta: core.IvReal, deg: int) -> List[core.IvReal]:
    """Taylor series of cos(alpha + beta * y) up to degree `deg`."""
    ca = mp.iv.cos(alpha)
    sa = mp.iv.sin(alpha)
    out = [mp.iv.mpf(0)] * (deg + 1)
    out[0] = ca
    pow_b = mp.iv.mpf(1)
    inv_fact = mp.iv.mpf(1)
    for k in range(1, deg + 1):
        pow_b = pow_b * beta
        inv_fact = inv_fact / mp.iv.mpf(k)
        # d^k/dy^k cos(alpha + beta*y)|_{0} / k!
        mod4 = k % 4
        if mod4 == 0:
            c = ca
        elif mod4 == 1:
            c = -sa
        elif mod4 == 2:
            c = -ca
        else:
            c = sa
        out[k] = c * pow_b * inv_fact
    return out


def _legendre_linear_poly(d_max: int, a0: core.IvReal, a1: core.IvReal) -> List[List[core.IvReal]]:
    """Exact polynomials P_d(a0 + a1*y) for d = 0..d_max (each degree <= d)."""
    P: List[List[core.IvReal]] = [[mp.iv.mpf(1)]]
    if d_max >= 1:
        P.append([a0, a1])
    for n in range(1, d_max):
        c2n1 = mp.iv.mpf(2 * n + 1)
        cn = mp.iv.mpf(n)
        cn1 = mp.iv.mpf(n + 1)
        # ((2n+1)*(a0 + a1*y)*P[n] - n*P[n-1]) / (n+1)
        pn = P[n]
        pnm1 = P[n - 1]
        deg_next = n + 1
        nxt = [mp.iv.mpf(0)] * (deg_next + 1)
        for i in range(len(pn)):
            nxt[i] = nxt[i] + c2n1 * a0 * pn[i]
            nxt[i + 1] = nxt[i + 1] + c2n1 * a1 * pn[i]
        for i in range(len(pnm1)):
            nxt[i] = nxt[i] - cn * pnm1[i]
        P.append([v / cn1 for v in nxt])
    return P


def _precompute_maclaurin_even_g(
    T_iv: core.IvReal,
    N: int,
    c_norms: Sequence[core.IvReal],
    M_deg: int,
    n_mac: int,
    r0_mac: core.IvReal,
) -> Tuple[Dict[Tuple[int, int], List[core.IvReal]], Dict[Tuple[int, int], core.IvReal]]:
    """
    Compute rigorous Maclaurin series up to degree M_deg of g_{jk}(y) = 2*C_{jk}(y)
    for all even pairs (j <= k, j+k even), plus Cauchy circle upper bounds M_g(r0_mac).
    Uses exact change of variables t = T*(u - 1/2) + y*(1 - u), u in [0, 1].
    """
    xg, wg = core.iv_gauss_legendre_nodes_weights(n_mac)
    half = mp.iv.mpf(1) / mp.iv.mpf(2)
    one = mp.iv.mpf(1)
    two = mp.iv.mpf(2)
    pi_iv = mp.iv.pi

    even_pairs = [(j, k) for j in range(N) for k in range(j, N, 2)]
    mac_raw: Dict[Tuple[int, int], List[core.IvReal]] = {
        pair: [mp.iv.mpf(0)] * (M_deg + 1) for pair in even_pairs
    }

    for xi, wi in zip(xg, wg):
        # Map xi in [-1, 1] -> u = (1 + xi) / 2 in [0, 1], du = dxi / 2
        u = (one + xi) * half
        wq = wi * half
        v_coord = xi  # 2*u - 1 in [-1, 1]

        alpha = pi_iv * v_coord * half
        beta1 = pi_iv * (one - u) / T_iv
        beta2 = -pi_iv * u / T_iv

        c1 = _cos_linear_poly(alpha, beta1, M_deg)
        c2 = _cos_linear_poly(alpha, beta2, M_deg)
        c1_sq = _poly_mul_trunc(c1, c1, M_deg)
        c1_cu = _poly_mul_trunc(c1_sq, c1, M_deg)
        c2_sq = _poly_mul_trunc(c2, c2, M_deg)
        c2_cu = _poly_mul_trunc(c2_sq, c2, M_deg)
        w_cos = _poly_mul_trunc(c1_cu, c2_cu, M_deg)

        # Multiply by 2 * wq * (T - y)
        W = [mp.iv.mpf(0)] * (M_deg + 1)
        scale_t = two * wq * T_iv
        scale_m = -two * wq
        for m in range(M_deg + 1):
            W[m] = W[m] + scale_t * w_cos[m]
            if m + 1 <= M_deg:
                W[m + 1] = W[m + 1] + scale_m * w_cos[m]

        a1_z1 = two * (one - u) / T_iv
        a1_z2 = -two * u / T_iv
        P1 = _legendre_linear_poly(N - 1, v_coord, a1_z1)
        P2 = _legendre_linear_poly(N - 1, v_coord, a1_z2)

        for j, k in even_pairs:
            # P1[j] has degree j, P2[k] has degree k => product has degree j + k <= 2N-2
            poly_jk = _poly_mul_trunc(P1[j], P2[k], j + k)
            acc = mac_raw[(j, k)]
            for m in range(M_deg + 1):
                s = mp.iv.mpf(0)
                for d in range(min(len(poly_jk), m + 1)):
                    s = s + poly_jk[d] * W[m - d]
                acc[m] = acc[m] + s

    # Rigorous u-quadrature error bound on each Taylor coefficient c_m via Cauchy on |y| = r_q = 1.0
    # Map v in [-1, 1] with dist(v, [-1, 1]) <= R_v = 4.4
    r_q = one
    R_v = core.iv_rat("22/5")
    u_abs_ub = (one + mp.iv.sqrt((one + R_v) ** 2 + R_v ** 2)) * half
    imag_cos = pi_iv * R_v * half + pi_iv * u_abs_ub * r_q / T_iv
    Z_v = mp.iv.sqrt((one + R_v) ** 2 + R_v ** 2) + two * u_abs_ub * r_q / T_iv
    Q_v = _legendre_abs_bound(N - 1, Z_v)
    c6_v = core.iv_cosh(imag_cos) ** 6
    gl_pref = core.iv_gl_error_bound(n_mac, one, R_v, one)  # factor on int_{-1}^1

    # Circle upper bound M_g(r0_mac) for u in [0, 1], |y| = r0_mac (used by Maclaurin tail on [0, y0])
    imag_g = pi_iv * r0_mac / T_iv
    Z_g = one + two * r0_mac / T_iv
    Q_g = _legendre_abs_bound(N - 1, Z_g)
    c6_g = core.iv_cosh(imag_g) ** 6

    mac_out: Dict[Tuple[int, int], List[core.IvReal]] = {}
    M_g_out: Dict[Tuple[int, int], core.IvReal] = {}
    r_q_pows = [one]
    for _ in range(1, M_deg + 1):
        r_q_pows.append(r_q_pows[-1] * r_q)

    for j, k in even_pairs:
        norm_jk = c_norms[j] * c_norms[k]
        # Note int_0^1 (...) du = (1/2) int_{-1}^1 (...) dv, factor 2 cancels 1/2!
        M_integrand_v = two * (T_iv + r_q) * norm_jk * c6_v * Q_v[j] * Q_v[k]
        E_quad_rq = (gl_pref * half * M_integrand_v).b

        coeffs_jk = []
        for m in range(M_deg + 1):
            err_m = (mp.iv.mpf(E_quad_rq) / r_q_pows[m]).b
            coeffs_jk.append(norm_jk * mac_raw[(j, k)][m] + mp.iv.mpf([-err_m, err_m]))
        mac_out[(j, k)] = coeffs_jk

        M_g_out[(j, k)] = (two * (T_iv + r0_mac) * norm_jk * c6_g * Q_g[j] * Q_g[k]).b

    return mac_out, M_g_out


# =============================================================================
# 3. GEOMETRY PRECOMPUTATION & PRIME-ONLY GRAM ASSEMBLY
# =============================================================================


def _build_arch_subintervals(y0: core.IvReal, T_iv: core.IvReal) -> List[Tuple[core.IvReal, core.IvReal]]:
    """Geometric subintervals on [y0, T] keeping a_s / r_s >= 3.0 and Im(y) < pi."""
    knots_str = ["0.05", "0.08", "0.13", "0.21", "0.34", "0.55", "0.90", "1.48", "2.40", "4.00", "5.50"]
    knots = [core.iv_rat(s) for s in knots_str]
    subs: List[Tuple[core.IvReal, core.IvReal]] = []
    for i in range(len(knots) - 1):
        a_s = knots[i]
        b_s = knots[i + 1]
        if core.iv_lt(a_s, y0):
            continue
        if core.iv_gt(a_s, T_iv) or (a_s.a == T_iv.a and a_s.b == T_iv.b):
            break
        if core.iv_gt(b_s, T_iv):
            b_s = T_iv
        if core.iv_lt(a_s, b_s):
            subs.append((a_s, b_s))
    return subs


def precompute_geometry_iv(T_str: str, N: int = BASIS_N) -> Dict[str, Any]:
    """
    Precompute pure-geometry interval convolution matrices and Maclaurin series
    (independent of chi) at mp.iv.dps = 65.
    """
    T_iv = core.iv_rat(T_str)
    half_T = T_iv / mp.iv.mpf(2)
    y0 = core.iv_rat("0.05")
    r0_mac = core.iv_rat("2")
    one = mp.iv.mpf(1)
    two = mp.iv.mpf(2)
    half = one / two

    c_norms = [mp.iv.sqrt(mp.iv.mpf(2 * j + 1) / two) for j in range(N)]

    xg_conv, wg_conv = core.iv_gauss_legendre_nodes_weights(N_CONV)
    R_u_conv = core.iv_rat("6")
    M_conv = _conv_cauchy_bounds(N, c_norms, R_u_conv)

    # 1. x = 0 convolution matrix C0
    C0 = _compute_conv_upper_iv(
        mp.iv.mpf(0), N, half_T, c_norms, xg_conv, wg_conv, M_conv, R_u_conv, even_only=True
    )

    # 2. Maclaurin Taylor series of g_{jk}(y) = 2*C_{jk}(y) on [0, y0]
    mac_even, M_g_r0 = _precompute_maclaurin_even_g(
        T_iv, N, c_norms, M_MAC_DEG, N_MAC_QUAD, r0_mac
    )
    # Cross-check g_{jk}(0) == 2*C0_{jk}
    for (j, k), coeffs in mac_even.items():
        diff0 = coeffs[0] - two * C0[j][k]
        assert core.iv_contains_zero(diff0), (
            f"Maclaurin c_0 vs 2*C0 mismatch at ({j},{k}): {diff0}"
        )

    # 3. Composite Gauss-Legendre on [y0, T] for A_inf_xspace
    xg_arch, wg_arch = core.iv_gauss_legendre_nodes_weights(N_ARCH)
    subs = _build_arch_subintervals(y0, T_iv)
    R_u_arch = core.iv_rat("5/2")  # 2.5

    yq: List[core.IvReal] = []
    wq: List[core.IvReal] = []
    C_arch: List[List[List[core.IvReal]]] = []

    even_pairs = [(j, k) for j in range(N) for k in range(j, N, 2)]
    arch_quad_err: Dict[Tuple[int, int], core.IvReal] = {pair: mp.iv.mpf(0) for pair in even_pairs}

    for a_s, b_s in subs:
        m_s = (a_s + b_s) * half
        r_s = (b_s - a_s) * half
        y_im = r_s * R_u_arch
        y_min = a_s - y_im
        assert core.iv_pos(y_min), f"Archimedean subinterval [{a_s}, {b_s}] too wide for R_u=2.5"

        # Bound |F(y)| on {dist(u, [-1,1]) <= R_u_arch}:
        #   |t1| = |h0 * exp(-2y) / y| <= |h0| * exp(-2*y_min) / y_min
        #   |t2| = |g(y) * exp(-(1/2+a)*y) / (1 - exp(-2y))|
        #          <= |g(y)| * exp(-y_min/2) / (1 - exp(-2*y_min))
        k1_ub = mp.iv.exp(-two * y_min) / y_min
        k2_ub = mp.iv.exp(-half * y_min) / (-mp.iv.expm1(-two * y_min))

        imag_g = mp.iv.pi * y_im / T_iv
        c6_s = core.iv_cosh(imag_g) ** 6
        z_re = one + two * y_im / T_iv
        z_im = two * y_im / T_iv
        Z_s = mp.iv.sqrt((z_re ** 2) + (z_im ** 2))
        Q_s = _legendre_abs_bound(N - 1, Z_s)
        T_plus_y = T_iv + b_s + y_im

        for j, k in even_pairs:
            norm_jk = c_norms[j] * c_norms[k]
            M_g_s = two * T_plus_y * norm_jk * c6_s * Q_s[j] * Q_s[k]
            M_F_s = abs(C0[j][k]) * k1_ub + M_g_s * k2_ub
            err_s = core.iv_gl_error_bound(N_ARCH, r_s, R_u_arch, M_F_s)
            arch_quad_err[(j, k)] = arch_quad_err[(j, k)] + mp.iv.mpf(err_s.b)

        for xi, wi in zip(xg_arch, wg_arch):
            y_node = m_s + r_s * xi
            w_node = r_s * wi
            yq.append(y_node)
            wq.append(w_node)
            C_arch.append(
                _compute_conv_upper_iv(
                    y_node, N, half_T, c_norms, xg_conv, wg_conv, M_conv, R_u_conv, even_only=True
                )
            )

    # 4. Pole integral nodes on [0, T/2] and [T/2, T] for q=1 (zeta)
    xg_pole, wg_pole = core.iv_gauss_legendre_nodes_weights(N_POLE)
    R_u_pole = core.iv_rat("6")
    yp_list: List[core.IvReal] = []
    wp_list: List[core.IvReal] = []
    C_pole: List[List[List[core.IvReal]]] = []
    pole_err: Dict[Tuple[int, int], core.IvReal] = {pair: mp.iv.mpf(0) for pair in even_pairs}
    for pa, pb in ((mp.iv.mpf(0), half_T), (half_T, T_iv)):
        pm = (pa + pb) * half
        pr = (pb - pa) * half
        p_im = pr * R_u_pole
        p_re_max = pb + p_im
        c6_p = core.iv_cosh(mp.iv.pi * p_im / T_iv) ** 6
        Z_p = mp.iv.sqrt((one + two * p_im / T_iv) ** 2 + (two * p_im / T_iv) ** 2)
        Q_p = _legendre_abs_bound(N - 1, Z_p)
        cosh_ub = two * core.iv_cosh(p_re_max * half)
        for j, k in even_pairs:
            norm_jk = c_norms[j] * c_norms[k]
            M_pole_s = two * (T_iv + p_re_max) * norm_jk * c6_p * Q_p[j] * Q_p[k] * cosh_ub
            err_p = core.iv_gl_error_bound(N_POLE, pr, R_u_pole, M_pole_s)
            pole_err[(j, k)] = pole_err[(j, k)] + mp.iv.mpf(err_p.b)
        for xi, wi in zip(xg_pole, wg_pole):
            y_node = pm + pr * xi
            w_node = pr * wi
            yp_list.append(y_node)
            wp_list.append(w_node)
            C_pole.append(
                _compute_conv_upper_iv(
                    y_node, N, half_T, c_norms, xg_conv, wg_conv, M_conv, R_u_conv, even_only=True
                )
            )

    # 5. Prime powers p^r <= floor(exp(T))
    N_max = int(math.floor(math.exp(float(T_str))))
    vm = von_mangoldt_table(N_max)
    prime_logs: Dict[int, core.IvReal] = {}
    C_prime: List[List[List[core.IvReal]]] = []
    vm_weights: List[Tuple[int, core.IvReal]] = []
    for n, p in vm:
        if p not in prime_logs:
            prime_logs[p] = mp.iv.log(mp.iv.mpf(p))
        xn = mp.iv.log(mp.iv.mpf(n))
        Cn = _compute_conv_upper_iv(
            xn, N, half_T, c_norms, xg_conv, wg_conv, M_conv, R_u_conv, even_only=False
        )
        C_prime.append(Cn)
        vm_weights.append((n, prime_logs[p] / mp.iv.sqrt(mp.iv.mpf(n))))

    return {
        "T_str": T_str,
        "T_iv": T_iv,
        "y0": y0,
        "r0_mac": r0_mac,
        "N": N,
        "N_max": N_max,
        "num_prime_powers": len(vm),
        "even_pairs": even_pairs,
        "C0": C0,
        "mac_even": mac_even,
        "M_g_r0": M_g_r0,
        "yq": yq,
        "wq": wq,
        "C_arch": C_arch,
        "arch_quad_err": arch_quad_err,
        "yp": yp_list,
        "wp": wp_list,
        "C_pole": C_pole,
        "pole_err": pole_err,
        "C_prime": C_prime,
        "vm_weights": vm_weights,
    }


def assemble_gram_iv(spec: CharacterSpec, geom: Dict[str, Any]) -> List[List[core.IvComplex]]:
    """
    Assemble the purely prime-only interval Weil Gram matrix G_{chi, T} (N x N)
    from precomputed geometry, prime powers p^r <= exp(T), chi(p^r), and iv_A_inf_xspace.
    """
    N: int = geom["N"]
    T_iv: core.IvReal = geom["T_iv"]
    y0: core.IvReal = geom["y0"]
    r0_mac: core.IvReal = geom["r0_mac"]
    even_pairs: List[Tuple[int, int]] = geom["even_pairs"]
    C0: List[List[core.IvReal]] = geom["C0"]
    mac_even: Dict[Tuple[int, int], List[core.IvReal]] = geom["mac_even"]
    M_g_r0: Dict[Tuple[int, int], core.IvReal] = geom["M_g_r0"]
    yq: List[core.IvReal] = geom["yq"]
    wq: List[core.IvReal] = geom["wq"]
    C_arch: List[List[List[core.IvReal]]] = geom["C_arch"]
    arch_quad_err: Dict[Tuple[int, int], core.IvReal] = geom["arch_quad_err"]
    yp: List[core.IvReal] = geom["yp"]
    wp: List[core.IvReal] = geom["wp"]
    C_pole: List[List[List[core.IvReal]]] = geom["C_pole"]
    pole_err: Dict[Tuple[int, int], core.IvReal] = geom["pole_err"]
    C_prime: List[List[List[core.IvReal]]] = geom["C_prime"]
    vm_weights: List[Tuple[int, core.IvReal]] = geom["vm_weights"]

    log_q_pi = mp.iv.log(mp.iv.mpf(spec.q) / mp.iv.pi)
    two = mp.iv.mpf(2)
    half = mp.iv.mpf(1) / two

    G = [[mp.iv.mpc(0, 0) for _ in range(N)] for _ in range(N)]

    # 1. Diagonal + Archimedean + Zeta pole terms (nonzero ONLY when j+k is even)
    for j, k in even_pairs:
        h_even_yq = [two * C_arch[idx][j][k] for idx in range(len(yq))]
        arch_jk = core.iv_A_inf_xspace(
            spec=spec,
            h0=C0[j][k],
            h_even_maclaurin=mac_even[(j, k)],
            M_g_r0=M_g_r0[(j, k)],
            r0_mac=r0_mac,
            y0=y0,
            T_max=T_iv,
            yq=yq,
            wq=wq,
            h_even_yq=h_even_yq,
            quad_err_bound=arch_quad_err[(j, k)],
        )
        val_jk = C0[j][k] * log_q_pi + arch_jk

        if spec.q == 1:
            pole_sum = mp.iv.mpf(0)
            for idx in range(len(yp)):
                pole_sum = pole_sum + wp[idx] * (two * C_pole[idx][j][k]) * two * core.iv_cosh(yp[idx] * half)
            err_p = pole_err[(j, k)].b
            val_jk = val_jk + pole_sum + mp.iv.mpf([-err_p, err_p])

        val_c = mp.iv.mpc(val_jk, mp.iv.mpf(0))
        G[j][k] = val_c
        if k > j:
            G[k][j] = val_c

    # 2. Purely arithmetic prime sum (evaluated honestly on both G[j][k] and G[k][j])
    for (n, wt), Cn in zip(vm_weights, C_prime):
        c = core.iv_character_val(spec, n)
        if core.iv_c_contains_zero(c) and c.real.delta == 0 and c.imag.delta == 0:
            continue
        cc = core.iv_conj(c)
        for j in range(N):
            for k in range(j, N):
                # h_{jk}(+log n) = Cn[j][k], h_{jk}(-log n) = Cn[k][j]
                term_jk = wt * (c * Cn[j][k] + cc * Cn[k][j])
                G[j][k] = G[j][k] - term_jk
                if k > j:
                    # h_{kj}(+log n) = Cn[k][j], h_{kj}(-log n) = Cn[j][k]
                    term_kj = wt * (c * Cn[k][j] + cc * Cn[j][k])
                    G[k][j] = G[k][j] - term_kj

    return G


def verify_archimedean_tail_interval(geom: Dict[str, Any]) -> Dict[str, Any]:
    """
    Independently verify iv_A_inf_xspace on phi_1(x) = sqrt(1/2) * cos^3(pi*x/T)
    against frequency-space digamma integral (pure Gamma'/Gamma check,
    zero L-function or zero calls!). Reuses precomputed (0,0) geometry at T=4.0.
    """
    T_str = geom["T_str"]
    z0 = mp.iv.mpf(0)
    T_iv = geom["T_iv"] + z0
    y0 = geom["y0"] + z0
    r0_mac = geom["r0_mac"] + z0
    two = mp.iv.mpf(2)
    h0 = geom["C0"][0][0] + z0
    mac_00 = [c + z0 for c in geom["mac_even"][(0, 0)]]
    M_g_00 = geom["M_g_r0"][(0, 0)] + z0
    yq = [y + z0 for y in geom["yq"]]
    wq = [w + z0 for w in geom["wq"]]
    h_even_yq = [two * (c[0][0] + z0) for c in geom["C_arch"]]
    err_tot = geom["arch_quad_err"][(0, 0)] + z0

    out: Dict[str, Any] = {}
    for cname in ("zeta", "chi_m3"):
        spec = CHARACTERS[cname]
        arch_iv = core.iv_A_inf_xspace(
            spec, h0, mac_00, M_g_00, r0_mac, y0, T_iv, yq, wq, h_even_yq, err_tot
        )
        # Frequency-space digamma cross-check (purely archimedean Gamma'/Gamma)
        with mp.workdps(75):
            T_mp = mp.mpf(T_str)
            hT = T_mp / 2

            def phi1_hat(w: mp.mpf) -> mp.mpf:
                def cos_mode(m: int) -> mp.mpf:
                    alpha = m * mp.pi / T_mp
                    diff = alpha * alpha - w * w
                    sgn = 1 if ((m - 1) // 2) % 2 == 0 else -1
                    if abs(diff) < mp.mpf("1e-20"):
                        return sgn * hT
                    return sgn * (2 * alpha / diff) * mp.cos(w * hT)

                return mp.sqrt(mp.mpf("0.5")) * (3 * cos_mode(1) + cos_mode(3)) / 4

            def freq_int(w: mp.mpf) -> mp.mpf:
                return (phi1_hat(w) ** 2) * mp.re(mp.digamma((mp.mpf("0.5") + spec.a + 1j * w) / 2))

            arch_f = mp.quad(freq_int, [-120, -10, 0, 10, 120]) / (2 * mp.pi)
            diff_f = abs(mp.mpf(arch_iv.mid) - arch_f)
        out[f"a_{spec.a}"] = {
            "arch_iv": core.format_enclosure(arch_iv, sig_digits=54),
            "freq_digamma_diff": float(diff_f),
        }
    return out


# =============================================================================
# 4. MAIN CERTIFICATION SUITE
# =============================================================================


def certify_weil_cholesky() -> Dict[str, Any]:
    """Run Cert 01 across T in {4.0, 5.5} and all 5 primary characters at dps=65."""
    mp.iv.dps = core.IV_DPS
    t_start = time.time()

    arch_check: Dict[str, Any] = {}
    results: Dict[str, Dict[str, Any]] = {cname: {} for cname in TARGET_CHARACTERS}
    all_cases: List[Dict[str, Any]] = []

    for T_str in T_VALUES:
        t_geom = time.time()
        # Assemble the purely prime-only Weil Gram matrices in mp.iv at guard precision
        # GRAM_ASSEMBLY_IV_DPS (82) so Weil cancellation O(1) -> O(1e-8) loses zero
        # target digits, then round outward to mp.iv.dps = 65 before LDL* certification.
        try:
            mp.iv.dps = GRAM_ASSEMBLY_IV_DPS
            geom = precompute_geometry_iv(T_str=T_str, N=BASIS_N)
            gram_hi_map = {cname: assemble_gram_iv(CHARACTERS[cname], geom) for cname in TARGET_CHARACTERS}
        finally:
            mp.iv.dps = core.IV_DPS
        if T_str == "4.0":
            arch_check = verify_archimedean_tail_interval(geom)
        geom_elapsed = round(time.time() - t_geom, 3)
        print(
            f"[Cert 01] Geometry+assembly T={T_str}, N={BASIS_N}, p^r<={geom['N_max']} "
            f"({geom['num_prime_powers']} terms) built in {geom_elapsed}s",
            flush=True,
        )

        zero_c = mp.iv.mpc(0, 0)
        for cname in TARGET_CHARACTERS:
            spec = CHARACTERS[cname]
            G_iv = [[g + zero_c for g in row] for row in gram_hi_map[cname]]
            ldl = core.iv_hermitian_ldl_certify(G_iv)
            eigs = core.iv_certify_eigs_and_cond(ldl)

            min_pivot_digits = min(p["certified_digits"] for p in ldl["pivots"])
            lmin_digits = eigs["lambda_min"]["certified_digits"]
            cond_digits = eigs["cond"]["certified_digits"]

            case_rec = {
                "character": cname,
                "q": spec.q,
                "a": spec.a,
                "is_real": spec.is_real,
                "T": float(T_str),
                "N": BASIS_N,
                "prime_power_cutoff": geom["N_max"],
                "num_prime_powers": geom["num_prime_powers"],
                "certified_spd": ldl["certified_spd"],
                "hermiticity_encloses_zero": ldl["hermiticity_encloses_zero"],
                "hermiticity_residual_max": ldl["hermiticity_residual_max"],
                "reconstruction_encloses_zero": ldl["reconstruction_encloses_zero"],
                "reconstruction_residual_max": ldl["reconstruction_residual_max"],
                "min_pivot": ldl["min_pivot"],
                "min_pivot_certified_digits": min_pivot_digits,
                "pivots": ldl["pivots"],
                "lambda_min_G": eigs["lambda_min"],
                "lambda_max_G": eigs["lambda_max"],
                "cond_G": eigs["cond"],
                "all_pivots_strictly_positive": all(core.iv_pos(d) for d in ldl["pivots_iv"]),
                "all_enclosures_ge_50_digits": (
                    min_pivot_digits >= 50.0 and lmin_digits >= 50.0 and cond_digits >= 50.0
                ),
            }
            assert case_rec["certified_spd"], f"SPD failed for {cname} T={T_str}"
            assert case_rec["all_pivots_strictly_positive"], f"Pivot <= 0 for {cname} T={T_str}"
            assert case_rec["all_enclosures_ge_50_digits"], (
                f"Sub-50 digit enclosure for {cname} T={T_str}: "
                f"pivots={min_pivot_digits}, lmin={lmin_digits}, cond={cond_digits}"
            )

            key = f"T{T_str}_N{BASIS_N}"
            results[cname][key] = case_rec
            all_cases.append(case_rec)
            print(
                f"  {cname:8s} | spd={case_rec['certified_spd']} "
                f"min_D={case_rec['min_pivot']['lo_bound']:.3e} ({min_pivot_digits:.1f}d) "
                f"lmin={eigs['lambda_min']['lo_bound']:.3e} "
                f"cond<={eigs['cond']['hi_bound']:.3e}",
                flush=True,
            )

    runtime = round(time.time() - t_start, 3)
    all_passed = (
        len(all_cases) == len(TARGET_CHARACTERS) * len(T_VALUES)
        and all(c["certified_spd"] for c in all_cases)
        and all(c["hermiticity_encloses_zero"] for c in all_cases)
        and all(c["reconstruction_encloses_zero"] for c in all_cases)
        and all(c["all_pivots_strictly_positive"] for c in all_cases)
        and all(c["all_enclosures_ge_50_digits"] for c in all_cases)
    )

    return {
        "certificate": "cert_01_weil_cholesky",
        "dps": core.IV_DPS,
        "basis": f"C^2_c cosine-tapered Legendre, N={BASIS_N}",
        "T_values": [float(t) for t in T_VALUES],
        "characters": list(TARGET_CHARACTERS),
        "anti_circularity": "Purely prime-only (zero zetazero/L-function calls)",
        "archimedean_tail_cross_check_T4": arch_check,
        "runtime_seconds": runtime,
        "summary": {
            "total_cases": len(all_cases),
            "all_certified_spd": all(c["certified_spd"] for c in all_cases),
            "all_enclosures_ge_50_digits": all(c["all_enclosures_ge_50_digits"] for c in all_cases),
            "min_certified_digits_overall": min(
                min(c["min_pivot_certified_digits"], c["lambda_min_G"]["certified_digits"], c["cond_G"]["certified_digits"])
                for c in all_cases
            ),
            "max_hermiticity_residual": max(c["hermiticity_residual_max"] for c in all_cases),
            "max_reconstruction_residual": max(c["reconstruction_residual_max"] for c in all_cases),
            "min_lambda_min_lo_bound": min(c["lambda_min_G"]["lo_bound"] for c in all_cases),
            "max_cond_hi_bound": max(c["cond_G"]["hi_bound"] for c in all_cases),
        },
        "all_passed": all_passed,
        "results": results,
    }


def update_partA_json(cert_key: str, cert_payload: Dict[str, Any]) -> Path:
    """Safely update cert_partA.json with cert_key and recompute overall all_passed."""
    out_path = MODULE_DIR / "cert_partA.json"
    if out_path.exists():
        data = json.loads(out_path.read_text())
    else:
        data = {"metadata": {"part": "A", "dps": core.IV_DPS, "characters": list(TARGET_CHARACTERS)}}
    data[cert_key] = cert_payload
    c1_ok = bool(data.get("cert_01_weil_cholesky", {}).get("all_passed", False))
    c2_ok = bool(data.get("cert_02_hermite_biehler", {}).get("all_passed", False))
    data["metadata"]["dps"] = core.IV_DPS
    data["all_passed"] = c1_ok and c2_ok
    out_path.write_text(json.dumps(data, indent=2) + "\n")
    return out_path


if __name__ == "__main__":
    payload = certify_weil_cholesky()
    out_file = update_partA_json("cert_01_weil_cholesky", payload)
    print(f"[Cert 01] Finished in {payload['runtime_seconds']}s; all_passed={payload['all_passed']}; saved {out_file}")
    assert payload["all_passed"], "Cert 01 failed!"
