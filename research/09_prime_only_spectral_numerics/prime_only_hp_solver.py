"""
Non-circular prime-only Galerkin-Rayleigh-Ritz spectral solver for the
Hilbert-Polya operator H_{chi, T} across the 6 benchmark primitive Dirichlet
characters (zeta, chi_m3, chi_m4, chi_5_real, chi_5_1, chi_7_1).

MATHEMATICAL CONVENTIONS (00_shared_spec/CONVENTIONS.md):
- Fourier transform: hat{h}(z) = int_{-infty}^{infty} h(x) exp(+i*z*x) dx.
- Involution: h^*(x) = conj(h(-x)), so hat{phi_k * phi_j^*}(z) = hat{phi_k}(z) * conj(hat{phi_j}(conj(z))).
- Self-adjoint generator: D_chi = +i d/dx, so hat{D_chi phi}(gamma) = +gamma * hat{phi}(gamma).
- Gram, Hamiltonian, and Krylov-Bogoliubov second-moment matrices:
    G_{jk} = T_chi(phi_k * phi_j^*)
    A_{jk} = T_chi((D_chi phi_k) * phi_j^*) = T_chi(+i d/dx (phi_k * phi_j^*))
    B_{jk} = T_chi((D_chi phi_k) * (D_chi phi_j)^*)

MATRIX INPUTS:
All matrix assembly (G, A, B), Hermiticity verification, Cholesky whitening,
Hermitian diagonalization (mp.eighe), and Krylov-Bogoliubov residual
estimates depend on prime powers p^r <= exp(T), character
values chi(p^r), and the archimedean digamma kernel (Gamma'/Gamma).
Reference zeros from `00_shared_spec/reference_zeros_for_validation_only.json`
are loaded ONLY in the post-diagonalization function `compare_with_reference_zeros`.
"""

from __future__ import annotations

import json
import math
import sys
import time
from dataclasses import dataclass
from pathlib import Path
from typing import Any, Dict, List, Sequence, Tuple

import mpmath as mp
import numpy as np

ROOT_DIR = Path(__file__).resolve().parent.parent
SHARED_DIR = ROOT_DIR / "00_shared_spec"
if str(SHARED_DIR) not in sys.path:
    sys.path.insert(0, str(SHARED_DIR))

# Strictly import only prime/character primitives; NEVER import zero finders or L-functions.
from conventions import CHARACTERS, CharacterSpec, mp_chi_val, von_mangoldt_table  # noqa: E402


BENCHMARK_ORDER: Tuple[str, ...] = (
    "zeta",
    "chi_m3",
    "chi_m4",
    "chi_5_real",
    "chi_5_1",
    "chi_7_1",
)

CUTOFF_SCHEDULE: Tuple[Tuple[float, int, float], ...] = (
    (4.0, 19, 25.0),
    (5.5, 19, 25.0),
    (7.0, 21, 25.0),
    (8.5, 21, 25.0),
)

MP_DPS = 36
KB_RESIDUAL_THRESHOLD = 2.0


@dataclass
class WindowGeometry:
    """Character-independent precomputed Hann-window convolution data at cutoff T."""

    T: float
    N: int
    omega_max: float
    omegas: List[mp.mpf]
    p_ns: List[int]
    H0: Any
    A0: Any
    B0: Any
    arch_G: Dict[int, Any]
    arch_A: Dict[int, Any]
    arch_B: Dict[int, Any]
    pole_G: Any
    pole_A: Any
    pole_B: Any
    Ep_re: List[List[mp.mpf]]
    Ep_im: List[List[mp.mpf]]
    Sw_re: List[List[mp.mpf]]
    Sw_im: List[List[mp.mpf]]
    Rw_re: List[List[mp.mpf]]
    Rw_im: List[List[mp.mpf]]
    R2w_re: List[List[mp.mpf]]
    R2w_im: List[List[mp.mpf]]
    Qw_re: List[List[mp.mpf]]
    Qw_im: List[List[mp.mpf]]
    precompute_seconds: float


def gl_nodes_mp(n: int, a: mp.mpf, b: mp.mpf) -> Tuple[List[mp.mpf], List[mp.mpf]]:
    """Compute n-point Gauss-Legendre nodes and weights on [a, b] in mpmath precision."""
    u0, _ = np.polynomial.legendre.leggauss(n)
    nodes: List[mp.mpf] = []
    weights: List[mp.mpf] = []
    half = mp.mpf("0.5") * (b - a)
    mid = mp.mpf("0.5") * (a + b)
    for xinit in u0:
        x = mp.mpf(float(xinit))
        for _ in range(3):
            p0, p1 = mp.mpf(1), x
            for k in range(2, n + 1):
                p2 = ((2 * k - 1) * x * p1 - (k - 1) * p0) / k
                p0, p1 = p1, p2
            dp = n * (x * p1 - p0) / (x * x - 1)
            x = x - p1 / dp
        p0, p1 = mp.mpf(1), x
        for k in range(2, n + 1):
            p2 = ((2 * k - 1) * x * p1 - (k - 1) * p0) / k
            p0, p1 = p1, p2
        dp = n * (x * p1 - p0) / (x * x - 1)
        w = 2 / ((1 - x * x) * dp * dp)
        nodes.append(mid + half * x)
        weights.append(half * w)
    return nodes, weights


def build_arch_nodes(T: float) -> Tuple[List[mp.mpf], List[mp.mpf]]:
    """
    Build dyadic-near-zero piecewise Gauss-Legendre quadrature nodes on [0, T]
    for the archimedean integral A_inf(h; a).
    """
    T_mp = mp.mpf(T)
    if not mp.isfinite(T_mp) or T_mp <= 0:
        raise ValueError("T must be finite and positive")
    bounds = [mp.mpf(x) for x in ("0", "0.01", "0.05", "0.2", "0.6")
              if mp.mpf(x) < T_mp]
    while bounds[-1] < T_mp:
        bounds.append(min(T_mp, bounds[-1] + mp.mpf("0.8")))
    yq: List[mp.mpf] = []
    wq: List[mp.mpf] = []
    for idx, (a0, b0) in enumerate(zip(bounds[:-1], bounds[1:])):
        n_gl = 20 if idx < 3 else 18
        ns_i, ws_i = gl_nodes_mp(n_gl, a0, b0)
        yq.extend(ns_i)
        wq.extend(ws_i)
    return yq, wq


def precompute_window_geometry(T: float, N: int, omega_max: float) -> WindowGeometry:
    """
    Precompute exact analytic Hann-window convolutions for basis functions
        phi_j(x) = cos^2(pi*x/T) * 1_{|x| <= T/2}(x) * exp(-i*omega_j*x),
    together with archimedean quadrature tables (for parities a in {0, 1}),
    the exact rank-2 q=1 pole kernel at z = +/- i/2, and prime-power nodes
    n = p^r <= exp(T). Contains zero character- or L-zero-specific information.
    """
    t0 = time.time()
    mp.mp.dps = MP_DPS
    T_mp = mp.mpf(T)
    if not mp.isfinite(T_mp) or T_mp <= 0 or N < 2 or not mp.isfinite(omega_max) or omega_max <= 0:
        raise ValueError("require finite positive T and omega_max and at least two frequencies")
    alpha = 2 * mp.pi / T_mp
    domega = 2 * mp.mpf(omega_max) / (N - 1)
    omegas = [-mp.mpf(omega_max) + j * domega for j in range(N)]

    # Hann window cos^2(pi*x/T) = 1/4 e^{-i*alpha*x} + 1/2 + 1/4 e^{+i*alpha*x}
    coeffs = [mp.mpf("0.25"), mp.mpf("0.5"), mp.mpf("0.25")]
    ms = [-1, 0, 1]

    yq, wq = build_arch_nodes(T)
    n_max = int(math.floor(math.exp(T)))
    vm = von_mangoldt_table(n_max)
    n_arch = len(yq)
    n_primes = len(vm)
    xs_pos = [mp.mpf(0)] + yq + [mp.log(n) for n, _ in vm]
    nx = len(xs_pos)

    E_re: List[List[mp.mpf]] = [[mp.mpf(0)] * nx for _ in range(2 * N - 1)]
    E_im: List[List[mp.mpf]] = [[mp.mpf(0)] * nx for _ in range(2 * N - 1)]
    S_re: List[List[mp.mpf]] = [[mp.mpf(0)] * nx for _ in range(N)]
    S_im: List[List[mp.mpf]] = [[mp.mpf(0)] * nx for _ in range(N)]
    R_re: List[List[mp.mpf]] = [[mp.mpf(0)] * nx for _ in range(N)]
    R_im: List[List[mp.mpf]] = [[mp.mpf(0)] * nx for _ in range(N)]
    R2_re: List[List[mp.mpf]] = [[mp.mpf(0)] * nx for _ in range(N)]
    R2_im: List[List[mp.mpf]] = [[mp.mpf(0)] * nx for _ in range(N)]
    Q_re: List[List[mp.mpf]] = [[mp.mpf(0)] * nx for _ in range(N)]
    Q_im: List[List[mp.mpf]] = [[mp.mpf(0)] * nx for _ in range(N)]

    for r, x in enumerate(xs_pos):
        L = T_mp - x
        c_e, s_e = mp.cos(mp.mpf(omega_max) * x), mp.sin(mp.mpf(omega_max) * x)
        cur_re, cur_im = L * c_e, L * s_e
        cs, sn = mp.cos(-domega * x / 2), mp.sin(-domega * x / 2)
        for s in range(2 * N - 1):
            E_re[s][r] = cur_re
            E_im[s][r] = cur_im
            cur_re, cur_im = cur_re * cs - cur_im * sn, cur_re * sn + cur_im * cs

        ca, sa = mp.cos(alpha * x / 2), mp.sin(alpha * x / 2)
        ca2, sa2 = ca * ca - sa * sa, 2 * ca * sa
        ea_re = {-2: ca2, -1: ca, 0: mp.mpf(1), 1: ca, 2: ca2}
        ea_im = {-2: -sa2, -1: -sa, 0: mp.mpf(0), 1: sa, 2: sa2}

        for d in range(N):
            sd_r = sd_i = rd_r = rd_i = r2d_r = r2d_i = qd_r = qd_i = mp.mpf(0)
            dom = d * domega
            for cm, m in zip(coeffs, ms):
                for cn, n in zip(coeffs, ms):
                    u = (m - n) * alpha - dom
                    arg = L * u / 2
                    fac = cm * cn * (mp.mpf(1) if arg == 0 else mp.sin(arg) / arg)
                    vr = fac * ea_re[m + n]
                    vi = fac * ea_im[m + n]
                    sd_r += vr
                    sd_i += vi
                    ma = -m * alpha
                    na = -n * alpha
                    rd_r += ma * vr
                    rd_i += ma * vi
                    r2d_r += na * vr
                    r2d_i += na * vi
                    mna = ma * na
                    qd_r += mna * vr
                    qd_i += mna * vi
            S_re[d][r] = sd_r
            S_im[d][r] = sd_i
            R_re[d][r] = rd_r
            R_im[d][r] = rd_i
            R2_re[d][r] = r2d_r
            R2_im[d][r] = r2d_i
            Q_re[d][r] = qd_r
            Q_im[d][r] = qd_i

    K_arch_by_a: Dict[int, List[mp.mpf]] = {}
    c_arch_0_by_a: Dict[int, mp.mpf] = {}
    for a_int in (0, 1):
        a_par = mp.mpf(a_int)
        K_arch_by_a[a_int] = [
            w * mp.exp(-(mp.mpf("0.5") + a_par) * y) / (1 - mp.exp(-2 * y))
            for y, w in zip(yq, wq)
        ]
        # Exact 2-term Taylor expansion at y=0 prevents piecewise cutoff discontinuity
        c1 = mp.mpf(2) - ((mp.mpf("0.5") - a_par) ** 2) / 2 + mp.mpf(1) / 6

        def f0(y: Any, ap: mp.mpf = a_par, c1v: mp.mpf = c1) -> mp.mpf:
            y_mp = mp.mpf(y)
            if y_mp < mp.mpf("1e-18"):
                return (ap - mp.mpf("2.5")) + c1v * y_mp
            return mp.exp(-2 * y_mp) / y_mp - 2 * mp.exp(-(mp.mpf("0.5") + ap) * y_mp) / (1 - mp.exp(-2 * y_mp))

        c_arch_0_by_a[a_int] = (
            mp.quad(f0, [0, mp.mpf("0.01"), mp.mpf("0.1"), mp.mpf("0.5"), mp.mpf("1.5"), T_mp])
            + mp.gammainc(0, 2 * T_mp)
        )

    p_weights = [2 * mp.log(p) / mp.sqrt(n) for n, p in vm]
    p_ns = [n for n, _ in vm]
    p_start = 1 + n_arch

    Sw_re = [[S_re[d][p_start + i] * p_weights[i] for i in range(n_primes)] for d in range(N)]
    Sw_im = [[S_im[d][p_start + i] * p_weights[i] for i in range(n_primes)] for d in range(N)]
    Rw_re = [[R_re[d][p_start + i] * p_weights[i] for i in range(n_primes)] for d in range(N)]
    Rw_im = [[R_im[d][p_start + i] * p_weights[i] for i in range(n_primes)] for d in range(N)]
    R2w_re = [[R2_re[d][p_start + i] * p_weights[i] for i in range(n_primes)] for d in range(N)]
    R2w_im = [[R2_im[d][p_start + i] * p_weights[i] for i in range(n_primes)] for d in range(N)]
    Qw_re = [[Q_re[d][p_start + i] * p_weights[i] for i in range(n_primes)] for d in range(N)]
    Qw_im = [[Q_im[d][p_start + i] * p_weights[i] for i in range(n_primes)] for d in range(N)]

    H0 = mp.zeros(N, N)
    A0 = mp.zeros(N, N)
    B0 = mp.zeros(N, N)
    arch_G = {0: mp.zeros(N, N), 1: mp.zeros(N, N)}
    arch_A = {0: mp.zeros(N, N), 1: mp.zeros(N, N)}
    arch_B = {0: mp.zeros(N, N), 1: mp.zeros(N, N)}

    for a_int in (0, 1):
        Ka = K_arch_by_a[a_int]
        c_eff = c_arch_0_by_a[a_int] + 2 * sum(Ka)
        EK_re = [[2 * Ka[i] * E_re[s][1 + i] for i in range(n_arch)] for s in range(2 * N - 1)]
        EK_im = [[2 * Ka[i] * E_im[s][1 + i] for i in range(n_arch)] for s in range(2 * N - 1)]
        for j in range(N):
            for k in range(N):
                s = j + k
                d = abs(k - j)
                sgn = 1 if k >= j else -1
                if a_int == 0:
                    h0v = E_re[s][0] * S_re[d][0]
                    r0v = sgn * (E_re[s][0] * R_re[d][0])
                    r20v = sgn * (E_re[s][0] * R2_re[d][0])
                    q0v = E_re[s][0] * Q_re[d][0]
                    H0[j, k] = h0v
                    A0[j, k] = omegas[k] * h0v + r0v
                    B0[j, k] = omegas[j] * omegas[k] * h0v + omegas[j] * r0v + omegas[k] * r20v + q0v
                hg = mp.fdot(EK_re[s], S_re[d][1:p_start]) - sgn * mp.fdot(EK_im[s], S_im[d][1:p_start])
                rg = sgn * mp.fdot(EK_re[s], R_re[d][1:p_start]) - mp.fdot(EK_im[s], R_im[d][1:p_start])
                arch_G[a_int][j, k] = c_eff * H0[j, k] - hg
                arch_A[a_int][j, k] = c_eff * A0[j, k] - (omegas[k] * hg + rg)
                if k >= j:
                    r2g = mp.fdot(EK_re[s], R2_re[d][1:p_start]) - mp.fdot(EK_im[s], R2_im[d][1:p_start])
                    qg = mp.fdot(EK_re[s], Q_re[d][1:p_start]) - mp.fdot(EK_im[s], Q_im[d][1:p_start])
                    bv = c_eff * B0[j, k] - (omegas[j] * omegas[k] * hg + omegas[j] * rg + omegas[k] * r2g + qg)
                    arch_B[a_int][j, k] = bv
                    arch_B[a_int][k, j] = bv

    # Exact rank-2 analytic evaluation of int (phi_k * phi_j^*)(x) * 2*cosh(x/2) dx for q=1:
    # int h(x) 2 cosh(x/2) dx = hat{h}(-i/2) + hat{h}(+i/2), with hat{phi_k * phi_j^*}(z) = hat{phi_k}(z) conj(hat{phi_j}(conj(z))).
    def phi_hat(j: int, z: mp.mpc) -> mp.mpc:
        tot = mp.mpc(0)
        om = omegas[j]
        for cm, m in zip(coeffs, ms):
            arg = (m * alpha - om + z) * T_mp / 2
            snc = mp.mpf(1) if arg == 0 else mp.sin(arg) / arg
            tot += cm * T_mp * snc
        return tot

    zm = mp.mpc(0, "-0.5")
    zp = mp.mpc(0, "0.5")
    phm = [phi_hat(j, zm) for j in range(N)]
    php = [phi_hat(j, zp) for j in range(N)]
    pole_G = mp.zeros(N, N)
    pole_A = mp.zeros(N, N)
    pole_B = mp.zeros(N, N)
    for j in range(N):
        for k in range(N):
            pole_G[j, k] = mp.re(phm[k] * mp.conj(php[j]) + php[k] * mp.conj(phm[j]))
            pole_A[j, k] = mp.re(zm * phm[k] * mp.conj(php[j]) + zp * php[k] * mp.conj(phm[j]))
            pole_B[j, k] = mp.re((zm ** 2) * phm[k] * mp.conj(php[j]) + (zp ** 2) * php[k] * mp.conj(phm[j]))

    Ep_re = [E_re[s][p_start:] for s in range(2 * N - 1)]
    Ep_im = [E_im[s][p_start:] for s in range(2 * N - 1)]
    return WindowGeometry(
        T=T,
        N=N,
        omega_max=omega_max,
        omegas=omegas,
        p_ns=p_ns,
        H0=H0,
        A0=A0,
        B0=B0,
        arch_G=arch_G,
        arch_A=arch_A,
        arch_B=arch_B,
        pole_G=pole_G,
        pole_A=pole_A,
        pole_B=pole_B,
        Ep_re=Ep_re,
        Ep_im=Ep_im,
        Sw_re=Sw_re,
        Sw_im=Sw_im,
        Rw_re=Rw_re,
        Rw_im=Rw_im,
        R2w_re=R2w_re,
        R2w_im=R2w_im,
        Qw_re=Qw_re,
        Qw_im=Qw_im,
        precompute_seconds=time.time() - t0,
    )


def assemble_prime_only_matrices(
    spec: CharacterSpec, geom: WindowGeometry
) -> Tuple[Any, Any, Any, float, float]:
    """
    Assemble the N x N Gram matrix G_{chi, T}, Hamiltonian matrix A_{chi, T},
    and Krylov-Bogoliubov second-moment matrix B_{chi, T} purely from prime
    powers n = p^r <= exp(T), character values chi(n), and Gamma'/Gamma.

    All entries (j, k) of G and A are evaluated independently so the reported
    Hermiticity errors ||G - G^*||_inf and ||A - A^*||_inf are empirical checks.
    """
    mp.mp.dps = MP_DPS
    N = geom.N
    q = spec.q
    a = spec.a
    omegas = geom.omegas
    log_qp = mp.log(mp.mpf(q) / mp.pi)

    G = log_qp * geom.H0 + geom.arch_G[a]
    A = log_qp * geom.A0 + geom.arch_A[a]
    B = log_qp * geom.B0 + geom.arch_B[a]
    if q == 1:
        G += geom.pole_G
        A += geom.pole_A
        B += geom.pole_B

    n_p = len(geom.p_ns)
    chi_re = [mp.re(mp_chi_val(spec, n)) for n in geom.p_ns]
    chi_im = [mp.im(mp_chi_val(spec, n)) for n in geom.p_ns]
    act = [i for i in range(n_p) if chi_re[i] != 0 or chi_im[i] != 0]

    CE_re = [
        [chi_re[i] * geom.Ep_re[s][i] - chi_im[i] * geom.Ep_im[s][i] for i in act]
        for s in range(2 * N - 1)
    ]
    CE_im = [
        [chi_re[i] * geom.Ep_im[s][i] + chi_im[i] * geom.Ep_re[s][i] for i in act]
        for s in range(2 * N - 1)
    ]

    if q > 1:
        Swr = [[geom.Sw_re[d][i] for i in act] for d in range(N)]
        Swi = [[geom.Sw_im[d][i] for i in act] for d in range(N)]
        Rwr = [[geom.Rw_re[d][i] for i in act] for d in range(N)]
        Rwi = [[geom.Rw_im[d][i] for i in act] for d in range(N)]
        R2wr = [[geom.R2w_re[d][i] for i in act] for d in range(N)]
        R2wi = [[geom.R2w_im[d][i] for i in act] for d in range(N)]
        Qwr = [[geom.Qw_re[d][i] for i in act] for d in range(N)]
        Qwi = [[geom.Qw_im[d][i] for i in act] for d in range(N)]
    else:
        Swr, Swi = geom.Sw_re, geom.Sw_im
        Rwr, Rwi = geom.Rw_re, geom.Rw_im
        R2wr, R2wi = geom.R2w_re, geom.R2w_im
        Qwr, Qwi = geom.Qw_re, geom.Qw_im

    for j in range(N):
        for k in range(N):
            s = j + k
            d = abs(k - j)
            sgn = 1 if k >= j else -1
            cer, cei = CE_re[s], CE_im[s]
            hp = mp.fdot(cer, Swr[d]) - sgn * mp.fdot(cei, Swi[d])
            rp = sgn * mp.fdot(cer, Rwr[d]) - mp.fdot(cei, Rwi[d])
            G[j, k] -= hp
            A[j, k] -= omegas[k] * hp + rp
            if k >= j:
                r2p = mp.fdot(cer, R2wr[d]) - mp.fdot(cei, R2wi[d])
                qp = mp.fdot(cer, Qwr[d]) - mp.fdot(cei, Qwi[d])
                bp = omegas[j] * omegas[k] * hp + omegas[j] * rp + omegas[k] * r2p + qp
                B[j, k] -= bp
                if j != k:
                    B[k, j] -= bp

    g_herm_err = float(max(abs(G[j, k] - mp.conj(G[k, j])) for j in range(N) for k in range(N)))
    a_herm_err = float(max(abs(A[j, k] - mp.conj(A[k, j])) for j in range(N) for k in range(N)))
    return G, A, B, g_herm_err, a_herm_err


def diagonalize_prime_only(
    G: Any, A: Any, B: Any, kb_threshold: float = KB_RESIDUAL_THRESHOLD
) -> Dict[str, Any]:
    """
    Symmetrize (to machine precision), factor G = L * L^* via Hermitian Cholesky,
    compress H = L^{-1} * A * L^{-*}, diagonalize via mp.eighe, and compute
    prime-only Krylov-Bogoliubov residual bounds eps_k = sqrt(c_k^* B c_k - lambda_k^2).
    """
    mp.mp.dps = MP_DPS
    N = G.rows
    G_h = mp.mpf("0.5") * (G + G.transpose_conj())
    A_h = mp.mpf("0.5") * (A + A.transpose_conj())
    B_h = mp.mpf("0.5") * (B + B.transpose_conj())

    g_evals_raw, _ = mp.eighe(G_h)
    g_evals = sorted(float(v) for v in g_evals_raw)
    lmin_G = g_evals[0]
    lmax_G = g_evals[-1]
    if lmin_G <= 0:
        raise ValueError(f"Gram matrix failed positive definiteness: lambda_min(G) = {lmin_G}")
    cond_G = lmax_G / lmin_G

    L_chol = mp.cholesky(G_h)
    L_inv = L_chol ** -1
    H_T = L_inv * A_h * L_inv.transpose_conj()
    H_T = mp.mpf("0.5") * (H_T + H_T.transpose_conj())

    eigvals, eigvecs = mp.eighe(H_T)
    order = sorted(range(N), key=lambda idx: float(eigvals[idx]))
    eigvals_sorted = [eigvals[idx] for idx in order]

    V = mp.zeros(N, N)
    for col, idx in enumerate(order):
        for row in range(N):
            V[row, col] = eigvecs[row, idx]

    C = L_inv.transpose_conj() * V
    BC = B_h * C

    raw_spectrum: List[Dict[str, Any]] = []
    for col in range(N):
        lam = eigvals_sorted[col]
        cBc = mp.re(sum(mp.conj(C[r, col]) * BC[r, col] for r in range(N)))
        diff = cBc - lam * lam
        kb_res = float(mp.sqrt(diff)) if mp.isfinite(diff) and diff >= 0 else None
        passes = kb_res is not None and kb_res <= kb_threshold
        lam_f = float(lam)
        raw_spectrum.append(
            {
                "eigenvalue": lam_f,
                "kb_residual": kb_res,
                "residual_variance_estimate": float(diff) if mp.isfinite(diff) else None,
                "passes_residual_filter": passes,
                "certified": passes,  # Legacy spelling for the numerical filter.
            }
        )

    cert_pos = [item for item in raw_spectrum if item["passes_residual_filter"] and item["eigenvalue"] > 0]
    cert_neg_desc = sorted(
        [item for item in raw_spectrum if item["passes_residual_filter"] and item["eigenvalue"] < 0],
        key=lambda item: item["eigenvalue"],
        reverse=True,
    )

    return {
        "lambda_min_G": lmin_G,
        "lambda_max_G": lmax_G,
        "cond_G": cond_G,
        "is_strictly_positive_definite": True,
        "raw_spectrum": raw_spectrum,
        "certified_positive": cert_pos[:6],
        "certified_negative_desc": cert_neg_desc[:6],
    }


def solve_all_prime_only(
    schedule: Sequence[Tuple[float, int, float]] = CUTOFF_SCHEDULE,
    characters: Sequence[str] = BENCHMARK_ORDER,
) -> Dict[str, Any]:
    """Run the strictly prime-only spectral solver across all cutoffs and characters."""
    cutoffs = [float(T) for T, _, _ in schedule]
    if len(cutoffs) != len(set(cutoffs)):
        raise ValueError("the trajectory format requires a distinct cutoff for each pencil")
    t_total_start = time.time()
    results: Dict[str, Any] = {
        "metadata": {
            "scope": "Fixed-grid arithmetic assembly; reference zeros used only after diagonalization. Legacy certified fields mean passing a numerical residual filter. They have no interval error enclosure or multiplicity guarantee. Comparisons pair equal ranks on each filtered branch; a missed lower ordinate can shift all later comparisons.",
            "basis": "Hann-windowed complex exponentials cos^2(pi*x/T) * 1_{|x|<=T/2} * exp(-i*omega_j*x)",
            "generator": "D_chi = +i d/dx",
            "fourier_convention": "hat{h}(z) = int h(x) exp(+i*z*x) dx",
            "mp_dps": MP_DPS,
            "kb_residual_threshold": KB_RESIDUAL_THRESHOLD,
            "cutoff_schedule": [
                {
                    "T": T,
                    "N": N,
                    "omega_max": om,
                    "N_max": int(math.floor(math.exp(T))),
                    "num_prime_powers": len(von_mangoldt_table(int(math.floor(math.exp(T))))),
                }
                for T, N, om in schedule
            ],
        },
        "characters": {},
    }

    for cname in characters:
        spec = CHARACTERS[cname]
        results["characters"][cname] = {
            "q": spec.q,
            "a": spec.a,
            "is_real": spec.is_real,
            "description": spec.description,
            "trajectories": {},
        }

    for T, N, om in schedule:
        geom = precompute_window_geometry(T, N, om)
        t_key = str(float(T))
        n_max = int(math.floor(math.exp(T)))
        n_primes = len(geom.p_ns)
        for cname in characters:
            spec = CHARACTERS[cname]
            t_char0 = time.time()
            G, A, B, g_herm, a_herm = assemble_prime_only_matrices(spec, geom)
            diag = diagonalize_prime_only(G, A, B, kb_threshold=KB_RESIDUAL_THRESHOLD)
            dt_char = time.time() - t_char0
            results["characters"][cname]["trajectories"][t_key] = {
                "T": T,
                "N": N,
                "omega_max": om,
                "N_max": n_max,
                "num_prime_powers": n_primes,
                "runtime_seconds": round(dt_char, 4),
                "hermiticity_G_linf": g_herm,
                "hermiticity_A_linf": a_herm,
                **diag,
            }

    results["metadata"]["total_runtime_seconds"] = round(time.time() - t_total_start, 3)
    return results


# ============================================================================
# POST-DIAGONALIZATION VALIDATION ONLY (NEVER CALLED BEFORE EIGH)
# ============================================================================
def compare_with_reference_zeros(
    results: Dict[str, Any],
    ref_json_path: Path = SHARED_DIR / "reference_zeros_for_validation_only.json",
) -> Dict[str, Any]:
    """
    Post-hoc validation comparing prime-only Galerkin eigenvalues against
    00_shared_spec/reference_zeros_for_validation_only.json.
    """
    ref_data = json.loads(ref_json_path.read_text())["characters"]
    for cname, cblock in results["characters"].items():
        ref_pos = [float(z) for z in ref_data[cname]["first_5_pos_zeros"]]
        ref_neg = [float(z) for z in ref_data[cname]["first_5_neg_zeros_desc"]]
        cblock["reference_first_5_pos"] = ref_pos
        cblock["reference_first_5_neg_desc"] = ref_neg

        for _, traj in cblock["trajectories"].items():
            pos_eigs = [item["eigenvalue"] for item in traj["certified_positive"]]
            neg_eigs = [item["eigenvalue"] for item in traj["certified_negative_desc"]]

            pos_errs = [abs(pos_eigs[i] - ref_pos[i]) for i in range(min(len(pos_eigs), len(ref_pos)))]
            neg_errs = [abs(neg_eigs[i] - ref_neg[i]) for i in range(min(len(neg_eigs), len(ref_neg)))]

            asym_recovered = (
                abs(pos_eigs[0]) - abs(neg_eigs[0]) if pos_eigs and neg_eigs else None
            )
            asym_reference = abs(ref_pos[0]) - abs(ref_neg[0]) if ref_pos and ref_neg else None

            traj["posthoc_validation"] = {
                "pos_abs_errors": pos_errs,
                "neg_abs_errors": neg_errs,
                "max_pos_err_first4": max(pos_errs[:4]) if len(pos_errs) >= 4 else None,
                "max_neg_err_first4": max(neg_errs[:4]) if len(neg_errs) >= 4 else None,
                "lowest_pos_abs_err": pos_errs[0] if pos_errs else None,
                "lowest_neg_abs_err": neg_errs[0] if neg_errs else None,
                "asymmetry_gap_recovered": asym_recovered,
                "asymmetry_gap_reference": asym_reference,
            }
    return results


def main() -> int:
    out_path = Path(__file__).resolve().parent / "prime_eigenvalues.json"
    results = solve_all_prime_only()
    results = compare_with_reference_zeros(results)
    out_path.write_text(json.dumps(results, indent=2, allow_nan=False))

    print(
        f"Prime-only spectral computation finished in "
        f"{results['metadata']['total_runtime_seconds']:.2f}s (mp_dps={MP_DPS})."
    )
    for cname in BENCHMARK_ORDER:
        cblock = results["characters"][cname]
        print(f"\n=== {cname} (q={cblock['q']}, a={cblock['a']}, real={cblock['is_real']}) ===")
        for t_key, traj in cblock["trajectories"].items():
            val = traj["posthoc_validation"]
            pos_str = ", ".join(f"{x['eigenvalue']:.8f}" for x in traj["certified_positive"][:4])
            neg_str = ", ".join(f"{x['eigenvalue']:.8f}" for x in traj["certified_negative_desc"][:4])
            max_errors = [val["max_pos_err_first4"], val["max_neg_err_first4"]]
            summaries = [f"{err:.2e}" if err is not None else "n/a" for err in max_errors]
            print(
                f"  T={t_key} (p^r<={traj['N_max']}, N={traj['N']}): "
                f"herm=({traj['hermiticity_G_linf']:.1e}, {traj['hermiticity_A_linf']:.1e}), "
                f"lmin(G)={traj['lambda_min_G']:.2e}, cond(G)={traj['cond_G']:.2e}, "
                f"max_err4=(+{summaries[0]}, -{summaries[1]})"
            )
            print(f"    neg: [{neg_str}]")
            print(f"    pos: [{pos_str}]")
    print(f"\nSaved results to {out_path}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
