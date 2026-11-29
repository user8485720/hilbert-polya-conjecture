#!/usr/bin/env python3
"""
Module 06: Canonical Dirac Differential Systems and Arithmetic
Krein-Gelfand-Levitan (KGL) Reconstruction.

Strictly obeys 00_shared_spec/CONVENTIONS.md:
  - Spectral variable: s = 1/2 + i*z, xi_chi(z) = eps(chi)^(-1/2) * Lambda(1/2 + i*z, chi).
  - Exact reality on R for all primitive chi: conj(xi_chi(conj(z))) = xi_chi(z).
  - Fourier transform: hat{h}(z) = int_{-infty}^{infty} h(x) * exp(+i*z*x) dx.
  - Anti-circularity: ALL prime-only reconstructions (Suzuki's screw function
    Psi_chi(t), KGL accelerant k_{chi,delta}, discrete KGL solves
    (I + K_{chi,r}) g_r = -k_{chi,r}, and canonical Hamiltonians M_chi(t)) use
    STRICTLY prime powers p^r <= exp(2 * T_max), chi(p^r), and Gamma'/Gamma
    (NO zeros, NO xi_chi evaluations, NO L-function evaluations).
  - Post-hoc verification (Section B) checks:
      1. KGL vs canonical-ODE transfer matrix consistency E_KGL(L, z) == E_ODE(T, z),
      2. Finite-band Parseval comparison with the Toeplitz quadratic form (the Weil term uses reflected f),
      3. Inverse-Fourier reconstruction of k_{chi,delta}(u) from 1/|E_ODE(T, x)|^2 - 1,
      4. Suzuki's meromorphic inner function Theta_{chi,omega}(z) = xi_chi(z-i*omega)/xi_chi(z+i*omega)
         satisfying |Theta_{chi,omega}(z)| < 1 on C_+ and |Theta_{chi,omega}(x)| = 1 on R
         for omega in {0.1, 0.5, 1.5} across zeta, chi_m4, chi_5_1.
"""

from __future__ import annotations

import os

# Prevent multithreaded macOS Accelerate / OpenBLAS segfaults on large Cholesky solves.
os.environ.setdefault("VECLIB_MAXIMUM_THREADS", "1")
os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
os.environ.setdefault("OMP_NUM_THREADS", "1")

import json
import math
import sys
import time
from pathlib import Path
from typing import Dict, List, Tuple

import mpmath as mp
import numpy as np
from numpy.polynomial.legendre import leggauss
from scipy.linalg import solve_triangular, toeplitz

ROOT_DIR = Path(__file__).resolve().parent.parent
SHARED_DIR = ROOT_DIR / "00_shared_spec"
if str(SHARED_DIR) not in sys.path:
    sys.path.insert(0, str(SHARED_DIR))

import conventions as conv  # noqa: E402

OUT_DIR = Path(__file__).resolve().parent
TARGET_CHARACTERS = ("zeta", "chi_m4", "chi_5_1")
T_MAX = 2.5
TWO_T_MAX = 2.0 * T_MAX  # 5.0 -> max prime power floor(e^5) = 148
DELTA_BSPLINE = 0.4      # Cubic B-spline support [-0.4, 0.4]
R_MAX = TWO_T_MAX - DELTA_BSPLINE  # 4.6, so R_MAX + DELTA_BSPLINE = 5.0 = 2*T_MAX strictly!


# =============================================================================
# PART A: STRICTLY PRIME-ONLY ARITHMETIC RECONSTRUCTION (NO ZEROS, NO L-CALLS)
# =============================================================================

def eval_bspline_cubic(u: np.ndarray, delta: float) -> np.ndarray:
    """
    Normalized cubic B-spline B_delta = Lambda_{delta/2} * Lambda_{delta/2}
    supported on [-delta, delta], with int B_delta(u) du = 1 and Fourier
    transform hat{B_delta}(gamma) = sinc^4(gamma * delta / 4) >= 0.
    """
    h = delta / 2.0
    s = np.abs(u) / h
    out = np.zeros_like(s, dtype=float)
    m1 = s <= 1.0
    m2 = (s > 1.0) & (s < 2.0)
    out[m1] = (2.0 / 3.0 - s[m1] ** 2 + 0.5 * s[m1] ** 3) / h
    out[m2] = ((2.0 - s[m2]) ** 3) / (6.0 * h)
    return out


def eval_tent(u: np.ndarray, h: float) -> np.ndarray:
    """Unit-integral Fejer tent Lambda_h(u) = (1 - |u|/h)_+ / h supported on [-h, h]."""
    s = np.abs(u) / h
    out = np.zeros_like(s, dtype=float)
    m = s < 1.0
    out[m] = (1.0 - s[m]) / h
    return out


def _arch_screw_curve_no_pole(a: int, q: int, t: float) -> float:
    """
    Smooth archimedean component of Suzuki's screw function Psi_chi(t) for t >= 0
    (excluding the q=1 pole term 4*(exp(t/2)+exp(-t/2)-2), which is analytic
    and evaluated directly in closed form).
    """
    if abs(t) < 1e-15:
        return 0.0
    at = abs(float(t))
    at_mp = mp.mpf(at)
    h0 = at_mp / 2

    def integrand(y: mp.mpf) -> mp.mpf:
        y = mp.mpf(y)
        if y < mp.mpf("1e-14"):
            return h0 * (mp.mpf(a) - mp.mpf("2.5")) + mp.mpf("0.5")
        return h0 * mp.exp(-2 * y) / y - (at_mp - y) * mp.exp(-(mp.mpf("0.5") + a) * y) / (1 - mp.exp(-2 * y))

    pts = [mp.mpf(0), mp.mpf("0.01"), mp.mpf("0.2"), at_mp]
    pts = sorted(set(p for p in pts if p <= at_mp))
    val = h0 * mp.log(mp.mpf(q) / mp.pi)
    val += mp.quad(integrand, pts) + h0 * mp.gammainc(0, 2 * at_mp)
    return float(val)


_ARCH_SPLINE_CACHE: Dict[Tuple[int, int, float], Tuple] = {}


def _get_arch_screw_spline(spec: conv.CharacterSpec, max_T: float = TWO_T_MAX):
    """
    Cache the smooth archimedean spline once per (q, a, max_T).
    Subtracts the exact t -> 0 logarithmic singularity -0.5*t*log(t) and uses
    dense Chebyshev-clustered knots near 0 AND uniform resolution <= 0.0125
    everywhere on [0, max_T] so spline error is < 1e-12 across the whole domain.
    """
    key = (spec.q, spec.a, float(max_T))
    if key in _ARCH_SPLINE_CACHE:
        return _ARCH_SPLINE_CACHE[key]
    mp.mp.dps = 30
    # Combine quadratically clustered knots near 0 with uniform knots on [0, max_T]
    t_quad = max_T * ((np.linspace(0.0, 1.0, 121)) ** 2)
    t_unif = np.linspace(0.0, max_T, 801)
    t_knots = np.unique(np.round(np.concatenate([t_quad, t_unif]), 14))
    y_knots = np.array([_arch_screw_curve_no_pole(spec.a, spec.q, tk) for tk in t_knots])
    sing_knots = np.where(t_knots > 0, -0.5 * t_knots * np.log(np.maximum(t_knots, 1e-300)), 0.0)
    from scipy.interpolate import CubicSpline
    cs_smooth = CubicSpline(t_knots, y_knots - sing_knots, bc_type="natural")
    N_max = int(math.floor(math.exp(max_T)))
    vm = conv.von_mangoldt_table(N_max)
    _ARCH_SPLINE_CACHE[key] = (cs_smooth, vm)
    return cs_smooth, vm


def suzuki_screw_function(spec: conv.CharacterSpec, t_arr: np.ndarray, max_T: float = TWO_T_MAX) -> np.ndarray:
    """
    Evaluate Suzuki's prime-power screw function Psi_chi(t) on t_arr in [-max_T, max_T]:
      For t > 0: Psi_chi(t) = T_chi(r_t),  r_t(x) = (t - x) * 1_{[0, t]}(x), r_t(0) = t/2.
      For t < 0: Psi_chi(t) = conj(Psi_chi(-t)) = T_chi(r_{|t|}^*).
      Psi_chi(0) = 0.

    Strictly uses ONLY prime powers p^r <= exp(max_T) and Gamma'/Gamma.
    """
    t_arr = np.asarray(t_arr, dtype=float)
    abs_t = np.abs(t_arr)
    if np.max(abs_t) > max_T + 1e-12:
        raise ValueError(f"Requested |t|={np.max(abs_t)} exceeds arithmetic cutoff max_T={max_T}")

    cs_smooth, vm = _get_arch_screw_spline(spec, max_T=max_T)

    sing_eval = np.where(abs_t > 0, -0.5 * abs_t * np.log(np.maximum(abs_t, 1e-300)), 0.0)
    arch_vals = cs_smooth(abs_t) + sing_eval
    if spec.q == 1:
        arch_vals = arch_vals + 4.0 * (np.exp(0.5 * abs_t) + np.exp(-0.5 * abs_t) - 2.0)
    arch_vals = np.where(abs_t < 1e-15, 0.0, arch_vals)

    # Add prime-power sum strictly up to floor(exp(max_T))
    prime_vals = np.zeros_like(t_arr, dtype=complex)
    for n, p in vm:
        xn = math.log(n)
        lam = math.log(p)
        c = complex(conv.mp_chi_val(spec, n))
        if c == 0:
            continue
        mask_pos = (t_arr > xn)
        mask_neg = (t_arr < -xn)
        if np.any(mask_pos):
            prime_vals[mask_pos] -= (lam / math.sqrt(n)) * c * (t_arr[mask_pos] - xn)
        if np.any(mask_neg):
            prime_vals[mask_neg] -= (lam / math.sqrt(n)) * np.conj(c) * (-t_arr[mask_neg] - xn)

    return arch_vals.astype(complex) + prime_vals


def kgl_accelerant_bspline(
    spec: conv.CharacterSpec,
    xs: np.ndarray,
    delta: float = DELTA_BSPLINE,
    T_limit: float = TWO_T_MAX,
) -> Tuple[np.ndarray, int]:
    """
    Evaluate the arithmetic KGL accelerant k_{chi,delta}(x) = T_chi(B_delta(. - x))
    for x >= 0 (and x + delta <= T_limit), using ONLY prime powers p^r <= exp(T_limit)
    and Gamma'/Gamma.

    Uses piecewise Gauss-Legendre integration across the C^2 knot breakpoints of B_delta
    to achieve ~1e-15 quadrature precision.
    Returns (k_values, N_max_prime_power).
    """
    mp.mp.dps = 30
    xs = np.asarray(xs, dtype=float)
    if np.max(np.abs(xs)) + delta > T_limit + 1e-12:
        raise ValueError("x + delta exceeds T_limit = 2*T_max!")

    a = spec.a
    q = spec.q
    h = delta / 2.0
    B0 = eval_bspline_cubic(-xs, delta)
    res = B0 * math.log(q / math.pi)

    # Exact baseline archimedean coefficient C_arch_0 multiplying B0:
    def f_base(y: mp.mpf) -> mp.mpf:
        y = mp.mpf(y)
        if y < mp.mpf("1e-14"):
            return mp.mpf(a) - mp.mpf("2.5")
        return mp.exp(-2 * y) / y - 2 * mp.exp(-(mp.mpf("0.5") + a) * y) / (1 - mp.exp(-2 * y))

    C_arch_0 = float(
        mp.quad(f_base, [0, mp.mpf("0.01"), mp.mpf("0.2"), mp.mpf(T_limit)])
        + mp.gammainc(0, 2 * mp.mpf(T_limit))
    )
    arch = B0 * C_arch_0

    gl_n, gl_w = leggauss(16)
    knots_base = np.array([-2 * h, -h, 0.0, h, 2 * h])
    fine_grid = np.linspace(0.0, T_limit, int(math.ceil(T_limit / 0.25)) + 1)

    rem = np.zeros(len(xs), dtype=float)
    for idx, x in enumerate(xs):
        bpts = [0.0, T_limit]
        for k in knots_base:
            for pt in (x + k, -x + k):
                if 0.0 < pt < T_limit:
                    bpts.append(pt)
        if B0[idx] != 0.0:
            bpts.extend(fine_grid)
        bpts_arr = np.unique(np.round(bpts, 15))
        total_i = 0.0
        for j in range(len(bpts_arr) - 1):
            a0, b0 = bpts_arr[j], bpts_arr[j + 1]
            if B0[idx] == 0.0 and (b0 <= x - delta or a0 >= x + delta):
                continue
            pts = 0.5 * (a0 + b0) + 0.5 * (b0 - a0) * gl_n
            num = 2.0 * B0[idx] - eval_bspline_cubic(pts - x, delta) - eval_bspline_cubic(-pts - x, delta)
            den = 1.0 - np.exp(-2.0 * pts)
            vals = (num / den) * np.exp(-(0.5 + a) * pts)
            total_i += 0.5 * (b0 - a0) * float(np.dot(vals, gl_w))
        rem[idx] = total_i

    arch += rem
    res = res.astype(complex) + arch

    # Pole term for q == 1 (split across the 4 polynomial pieces of B_delta)
    if q == 1:
        pole = np.zeros(len(xs), dtype=float)
        for seg in range(-2, 2):
            a_seg = xs + seg * h
            b_seg = xs + (seg + 1) * h
            pts = 0.5 * (a_seg + b_seg)[:, None] + 0.5 * h * gl_n[None, :]
            Bp = eval_bspline_cubic(pts - xs[:, None], delta)
            pole += 0.5 * h * np.sum(Bp * 2.0 * np.cosh(pts / 2.0) * gl_w[None, :], axis=1)
        res += pole

    # Prime powers strictly <= exp(T_limit) = 148
    N_max = int(math.floor(math.exp(T_limit)))
    vm = conv.von_mangoldt_table(N_max)
    for n, p in vm:
        xn = math.log(n)
        lam = math.log(p)
        c = complex(conv.mp_chi_val(spec, n))
        if c != 0:
            res -= (lam / math.sqrt(n)) * (
                c * eval_bspline_cubic(xn - xs, delta)
                + np.conj(c) * eval_bspline_cubic(-xn - xs, delta)
            )
    return res, N_max


def solve_kgl_and_reconstruct_hamiltonian(
    spec: conv.CharacterSpec,
    L: float = R_MAX,
    N: int = 1600,
    delta: float = DELTA_BSPLINE,
    T_limit: float = TWO_T_MAX,
) -> Dict[str, object]:
    """
    Solve the discrete Arithmetic KGL integral equation
        (I + K_{chi,r}) g_r = -k_{chi,r}
    across ALL r in (0, L] (covering trace-normalized canonical time t in [0, tau(L)]
    with [0, 2.5] subset [0, tau(L)]) using Cholesky-Schur factorization in O(N^3)
    with trapezoidal weights.

    Reconstructs:
      - gamma_chi(r) = g_r(r) = alpha(r) + i*beta(r)
      - Zero-energy SL(2,R) matrizant Phi_chi(r), Phi'(r) = [[alpha, -beta], [-beta, -alpha]] Phi(r)
      - Trace-normalized canonical Hamiltonian M_chi(t) = (Phi^T Phi) / tr(Phi^T Phi)
        with trace clock dt/dr = 0.5 * tr(Phi^T Phi) >= 1.
    """
    dr = L / N
    diffs = np.arange(N + 1) * dr
    k_pos, n_max_prime = kgl_accelerant_bspline(spec, diffs, delta=delta, T_limit=T_limit)
    k_pos[0] = complex(k_pos[0].real, 0.0)
    if spec.is_real:
        k_pos = k_pos.real.astype(complex)

    # Build Hermitian Toeplitz kernel matrix K[i, j] = k((i - j)*dr)
    K = toeplitz(k_pos, np.conj(k_pos))
    w0 = np.ones(N + 1) * dr
    w0[0] *= 0.5
    sw0 = np.sqrt(w0)
    H0 = np.eye(N + 1) + (sw0[:, None] * K * sw0[None, :])
    H0 = 0.5 * (H0 + H0.conj().T)

    # Check strict positive definiteness at full interval
    wN = w0.copy()
    wN[-1] *= 0.5
    swN = np.sqrt(wN)
    HN = np.eye(N + 1) + (swN[:, None] * K * swN[None, :])
    HN = 0.5 * (HN + HN.conj().T)
    eigs_HN = np.linalg.eigvalsh(HN)
    min_eig_HN = float(eigs_HN[0])
    max_eig_HN = float(eigs_HN[-1])

    # Cholesky-Schur sweep: solves ALL prefix trapezoidal systems (I + K_M W_M) g_M = -k_M simultaneously
    Lchol = np.linalg.cholesky(H0)
    y = solve_triangular(Lchol, -sw0 * k_pos, lower=True)
    gammas = np.zeros(N + 1, dtype=complex)
    gammas[0] = -k_pos[0]
    diagL = np.diag(Lchol)
    gammas[1:] = ((y[1:] / np.conj(diagL[1:])) / sw0[1:]) / (0.5 + 0.5 / (np.abs(diagL[1:]) ** 2))

    # Full solution g_L at r = L and Fredholm residual checks across sample r checkpoints
    g_L = np.linalg.solve(HN, -swN * k_pos) / swN
    res_full = float(np.linalg.norm(g_L + K @ (wN * g_L) + k_pos) / max(1.0, float(np.linalg.norm(k_pos))))

    # Verify Fredholm residual explicitly at discrete checkpoints in (0, L]
    checkpoints_r = [0.25, 0.5, 1.0, 1.5, 2.0, 2.5, 3.5, L]
    checkpoint_residuals = {}
    for r_cp in checkpoints_r:
        M_cp = min(N, max(1, int(round(r_cp / dr))))
        w_cp = np.ones(M_cp + 1) * dr
        w_cp[0] *= 0.5
        w_cp[-1] *= 0.5
        sw_cp = np.sqrt(w_cp)
        K_cp = K[: M_cp + 1, : M_cp + 1]
        H_cp = np.eye(M_cp + 1) + (sw_cp[:, None] * K_cp * sw_cp[None, :])
        H_cp = 0.5 * (H_cp + H_cp.conj().T)
        g_cp = np.linalg.solve(H_cp, -sw_cp * k_pos[: M_cp + 1]) / sw_cp
        res_cp = float(
            np.linalg.norm(g_cp + K_cp @ (w_cp * g_cp) + k_pos[: M_cp + 1])
            / max(1.0, float(np.linalg.norm(k_pos[: M_cp + 1])))
        )
        min_eig_cp = float(np.linalg.eigvalsh(H_cp)[0])
        checkpoint_residuals[f"{M_cp * dr:.4f}"] = {
            "r": float(M_cp * dr),
            "fredholm_rel_residual": res_cp,
            "min_eig_I_plus_K": min_eig_cp,
            "gamma_r": [float(g_cp[-1].real), float(g_cp[-1].imag)],
            "gamma_cholesky_diff": float(abs(g_cp[-1] - gammas[M_cp])),
        }

    # Integrate Phi_chi(r) and build trace-normalized Hamiltonian M_chi(t)
    Phi = np.eye(2, dtype=float)
    r_grid = np.linspace(0.0, L, N + 1)
    tau_grid = np.zeros(N + 1, dtype=float)
    M_mid_list = np.zeros((N, 2, 2), dtype=float)
    M_node_list = np.zeros((N + 1, 2, 2), dtype=float)
    M_node_list[0] = 0.5 * np.eye(2, dtype=float)
    dt_list = np.zeros(N, dtype=float)
    sl2_err_max = 0.0

    for M in range(N):
        g_mid = 0.5 * (gammas[M] + gammas[M + 1])
        al, be = float(g_mid.real), float(g_mid.imag)
        Q = np.array([[al, -be], [-be, -al]], dtype=float)
        lam = math.hypot(al, be)
        if lam * dr < 1e-12:
            step = np.eye(2) + Q * dr
            step_half = np.eye(2) + Q * (0.5 * dr)
        else:
            step = math.cosh(lam * dr) * np.eye(2) + (math.sinh(lam * dr) / lam) * Q
            step_half = math.cosh(lam * 0.5 * dr) * np.eye(2) + (math.sinh(lam * 0.5 * dr) / lam) * Q

        Phi_mid = step_half @ Phi
        H_mid = Phi_mid.T @ Phi_mid
        tr_mid = float(np.trace(H_mid))
        M_mid_list[M] = H_mid / tr_mid
        dt = 0.5 * tr_mid * dr
        dt_list[M] = dt
        tau_grid[M + 1] = tau_grid[M] + dt

        Phi = step @ Phi
        sl2_err_max = max(sl2_err_max, abs(float(np.linalg.det(Phi)) - 1.0))
        H_node = Phi.T @ Phi
        M_node_list[M + 1] = H_node / float(np.trace(H_node))

    return {
        "L": L,
        "N": N,
        "dr": dr,
        "delta": delta,
        "T_limit": T_limit,
        "max_prime_power_used": n_max_prime,
        "r_grid": r_grid,
        "tau_grid": tau_grid,
        "k_pos": k_pos,
        "K_matrix": K,
        "wN": wN,
        "g_L": g_L,
        "gammas": gammas,
        "Phi_L": Phi,
        "M_mid_list": M_mid_list,
        "M_node_list": M_node_list,
        "dt_list": dt_list,
        "min_eig_HN": min_eig_HN,
        "max_eig_HN": max_eig_HN,
        "res_full": res_full,
        "sl2_err_max": sl2_err_max,
        "checkpoint_residuals": checkpoint_residuals,
    }


def propagate_canonical_ode(
    M_mid_list: np.ndarray,
    dt_list: np.ndarray,
    Phi_L: np.ndarray,
    z_arr: np.ndarray,
) -> Tuple[np.ndarray, np.ndarray, np.ndarray]:
    """
    Integrate the trace-normalized canonical system
        J * dY/dt = -z * M_chi(t) * Y(t, z),   Y(0, z) = I_2
    vectorized across complex spectral points z_arr, returning:
      - Y_all: (len(z_arr), 2, 2) transfer matrices Y(T, z)
      - E_ode: (len(z_arr),) Hermite-Biehler function A_1(T, z) - i*B_1(T, z)
               where [A_1; B_1] = Phi_L @ Y(T, z) @ [1; 0]
      - m_ode: (len(z_arr),) Weyl-Titchmarsh function B_1(T, z) / A_1(T, z)
    """
    z_arr = np.asarray(z_arr, dtype=complex)
    nz = len(z_arr)
    Y = np.broadcast_to(np.eye(2, dtype=complex), (nz, 2, 2)).copy()
    J = np.array([[0.0, -1.0], [1.0, 0.0]], dtype=float)

    for M_mat, dt in zip(M_mid_list, dt_list):
        detM = max(0.0, float(np.linalg.det(M_mat)))
        JM = J @ M_mat
        nu = 1j * z_arr * dt * math.sqrt(detM)  # (nz,)
        # sinc_h(nu) = sinh(nu)/nu
        small = np.abs(nu) < 1e-10
        c_nu = np.cosh(nu)
        s_nu = np.where(small, 1.0 + (nu ** 2) / 6.0, np.sinh(np.where(small, 1.0, nu)) / np.where(small, 1.0, nu))
        # Step matrix: cosh(nu)*I + (sinh(nu)/nu) * (z * dt * JM)
        factor = z_arr * dt * s_nu
        step = np.empty((nz, 2, 2), dtype=complex)
        step[:, 0, 0] = c_nu + factor * JM[0, 0]
        step[:, 0, 1] = factor * JM[0, 1]
        step[:, 1, 0] = factor * JM[1, 0]
        step[:, 1, 1] = c_nu + factor * JM[1, 1]
        Y = np.einsum("nij,njk->nik", step, Y)

    AB = np.einsum("ij,nj->ni", Phi_L.astype(complex), Y[:, :, 0])
    A1 = AB[:, 0]
    B1 = AB[:, 1]
    E_ode = A1 - 1j * B1
    m_ode = B1 / A1
    return Y, E_ode, m_ode


# =============================================================================
# PART B: POST-HOC VERIFICATION (CANONICAL ODE, SCATTERING, THETA_{chi,omega})
# =============================================================================

def xi_chi_safe(spec: conv.CharacterSpec, z: mp.mpc) -> mp.mpc:
    """
    Safe high-precision evaluation of xi_chi(z) = eps^(-1/2)*Lambda(1/2 + i*z, chi).
    For Im(z) > 0.25, uses exact Schwarz symmetry xi_chi(z) = conj(xi_chi(conj(z)))
    so Gamma((1/2 + a + i*conj(z))/2) is always evaluated in Re(s) > 1/4 without
    hitting removable poles at negative even integers. Also handles the removable
    s = 1 / s = 0 pole of (s-1)*zeta(s) for q = 1 (Lambda(1, chi_0) = 1/2).
    """
    z = mp.mpc(z)
    if mp.im(z) > mp.mpf("0.25"):
        return mp.conj(xi_chi_safe(spec, mp.conj(z)))
    if spec.q == 1:
        s = mp.mpf("0.5") + 1j * z
        if abs(s - 1) < mp.mpf("1e-18") or abs(s) < mp.mpf("1e-18"):
            return mp.mpc("0.5")
    return conv.xi_chi_mp(spec, z)


def verify_suzuki_inner_function(spec: conv.CharacterSpec) -> Dict[str, object]:
    """
    Verify Suzuki's meromorphic inner function
      Theta_{chi,omega}(z) = E_{chi,omega}^#(z) / E_{chi,omega}(z) = xi_chi(z - i*omega) / xi_chi(z + i*omega)
    (with E_{chi,omega}(z) = xi_chi(z + i*omega) in CONVENTIONS.md variable s = 1/2 + i*z)
    for omega in {0.1, 0.5, 1.5}:
      - |Theta_{chi,omega}(z)| < 1 on C_+
      - |Theta_{chi,omega}(x)| = 1 on R
    """
    mp.mp.dps = 30
    omegas = [0.1, 0.5, 1.5]
    c_plus_pts = [
        (-8.5, 0.25), (-4.1, 0.8), (-1.2, 0.15), (0.0, 0.4),
        (1.5, 0.2), (6.0, 1.0), (10.5, 2.0), (14.1, 0.5),
    ]
    real_pts = [-12.3, -6.1, -4.1329, -1.5, 0.0, 2.5, 6.0209, 10.7, 14.1347]

    out: Dict[str, object] = {}
    for w in omegas:
        w_mp = mp.mpf(str(w))
        c_plus_mods = []
        c_plus_samples = []
        for x, y in c_plus_pts:
            z = mp.mpc(x, y)
            num = xi_chi_safe(spec, z - 1j * w_mp)
            den = xi_chi_safe(spec, z + 1j * w_mp)
            th = num / den
            mod_th = float(abs(th))
            c_plus_mods.append(mod_th)
            c_plus_samples.append({
                "z": [x, y],
                "abs_Theta": mod_th,
                "abs_reciprocal_on_C_plus": float(1.0 / mod_th),
            })

        real_errs = []
        for x in real_pts:
            x_mp = mp.mpf(str(x))
            th_x = xi_chi_safe(spec, x_mp - 1j * w_mp) / xi_chi_safe(spec, x_mp + 1j * w_mp)
            real_errs.append(float(abs(abs(th_x) - 1)))

        out[f"omega_{w}"] = {
            "omega": w,
            "max_abs_on_C_plus": max(c_plus_mods),
            "min_abs_on_C_plus": min(c_plus_mods),
            "strictly_contractive_on_C_plus": bool(max(c_plus_mods) < 1.0),
            "max_abs_unit_circle_err_on_R": max(real_errs),
            "unimodular_on_R": bool(max(real_errs) < 1e-25),
            "samples_C_plus": c_plus_samples[:4],
        }
    return out


def run_full_verification() -> Dict[str, object]:
    t_start = time.time()
    print("=" * 72)
    print("Module 06: Canonical Dirac Systems & Arithmetic KGL Reconstruction")
    print("=" * 72)

    report: Dict[str, object] = {
        "conventions": {
            "spectral_variable": "s = 1/2 + i*z",
            "canonical_system": "J * y'(t) = -z * M_chi(t) * y(t), J = [[0,-1],[1,0]], tr(M_chi(t)) = 1",
            "suzuki_inner_function": "Theta_{chi,omega}(z) = xi_chi(z - i*omega) / xi_chi(z + i*omega) = E^#(z)/E(z)",
            "T_max": T_MAX,
            "two_T_max": TWO_T_MAX,
            "bspline_delta": DELTA_BSPLINE,
            "KGL_L_max": R_MAX,
            "max_prime_power_bound": int(math.floor(math.exp(TWO_T_MAX))),
        },
        "characters": {},
    }

    t_sample_grid = [0.0, 0.25, 0.5, 0.75, 1.0, 1.25, 1.5, 1.75, 2.0, 2.25, 2.5]
    psi_sample_grid = np.array([
        -5.0, -4.5, -3.5, -2.5, -2.0, -1.5, -1.0, -0.75, -0.5, -0.25, 0.0,
        0.25, 0.5, 0.75, 1.0, 1.5, 2.0, 2.5, 3.5, 4.5, 5.0
    ])

    for name in TARGET_CHARACTERS:
        spec = conv.CHARACTERS[name]
        print(f"\n--- Processing {name} (q={spec.q}, a={spec.a}, real={spec.is_real}) ---")

        # -----------------------------------------------------------------
        # 1. Suzuki's Screw Function Psi_chi(t) & Screw Gram Positivity
        # -----------------------------------------------------------------
        psi_vals = suzuki_screw_function(spec, psi_sample_grid, max_T=TWO_T_MAX)
        hermitian_err = float(np.max(np.abs(psi_vals - np.conj(psi_vals[::-1]))))

        # Screw kernel G_chi(u, v) = Psi(u) + conj(Psi(v)) - Psi(u - v) on [-2.5, 2.5]
        u_screw = np.linspace(-T_MAX, T_MAX, 51)
        u_diff = (u_screw[:, None] - u_screw[None, :]).ravel()
        psi_u = suzuki_screw_function(spec, u_screw, max_T=TWO_T_MAX)
        psi_diff = suzuki_screw_function(spec, u_diff, max_T=TWO_T_MAX).reshape(len(u_screw), len(u_screw))
        G_screw = psi_u[:, None] + np.conj(psi_u[None, :]) - psi_diff
        G_screw = 0.5 * (G_screw + G_screw.conj().T)
        eigs_G = np.linalg.eigvalsh(G_screw)
        min_eig_G = float(eigs_G[0])

        # Verify exact integral identity linking Psi_chi to k_{chi,delta}(x):
        # k_{chi,delta}(x) = int_{-h}^{h} Lambda_h(y) * (Psi(x-y+h) + Psi(x-y-h) - 2*Psi(x-y)) / h^2 dy
        h = DELTA_BSPLINE / 2.0
        x_test_psi = np.array([0.0, 0.75, 1.8, 3.2, 4.4])
        k_direct, _ = kgl_accelerant_bspline(spec, x_test_psi, delta=DELTA_BSPLINE, T_limit=TWO_T_MAX)
        _, vm_local = _get_arch_screw_spline(spec, max_T=TWO_T_MAX)
        kink_locs = [0.0] + [math.log(n) for n, _ in vm_local] + [-math.log(n) for n, _ in vm_local]
        gl_n, gl_w = leggauss(24)
        k_from_psi = np.zeros(len(x_test_psi), dtype=complex)
        for idx, x0 in enumerate(x_test_psi):
            # Split [-h, h] at 0 AND at every y = x0 - kink_loc + s where s in {-h, 0, +h}
            bpts = [-h, 0.0, h]
            for kl in kink_locs:
                for shift in (-h, 0.0, h):
                    yk = x0 - kl + shift
                    if -h < yk < h:
                        bpts.append(yk)
            # Cluster geometrically around y = x0 and y = x0 +/- h where Psi'' has -1/(2|t|) cusp!
            for center in (x0, x0 - h, x0 + h):
                for eps in (1e-6, 1e-5, 1e-4, 1e-3, 1e-2, 0.04):
                    for sgn in (-1.0, 1.0):
                        yp = center + sgn * eps
                        if -h < yp < h:
                            bpts.append(yp)
            bpts_arr = np.unique(np.round(bpts, 14))
            acc = 0.0 + 0.0j
            for j in range(len(bpts_arr) - 1):
                a0, b0 = bpts_arr[j], bpts_arr[j + 1]
                if b0 - a0 < 1e-14:
                    continue
                ys = 0.5 * (a0 + b0) + 0.5 * (b0 - a0) * gl_n
                wts = 0.5 * (b0 - a0) * gl_w
                arg = x0 - ys
                d2 = (
                    suzuki_screw_function(spec, arg + h, max_T=TWO_T_MAX)
                    + suzuki_screw_function(spec, arg - h, max_T=TWO_T_MAX)
                    - 2.0 * suzuki_screw_function(spec, arg, max_T=TWO_T_MAX)
                ) / (h ** 2)
                acc += np.sum(wts * eval_tent(ys, h) * d2)
            k_from_psi[idx] = acc
        psi_to_k_err = float(np.max(np.abs(k_direct - k_from_psi)))
        print(f"  Screw Hermitian err={hermitian_err:.2e}, min_eig(G_screw)={min_eig_G:.2e}, |k_direct - k_from_Psi|={psi_to_k_err:.2e}")

        # -----------------------------------------------------------------
        # 2. Arithmetic KGL Reconstruction at N=800 and N=1600 (Richardson)
        # -----------------------------------------------------------------
        kgl_800 = solve_kgl_and_reconstruct_hamiltonian(spec, L=R_MAX, N=800, delta=DELTA_BSPLINE, T_limit=TWO_T_MAX)
        kgl_1600 = solve_kgl_and_reconstruct_hamiltonian(spec, L=R_MAX, N=1600, delta=DELTA_BSPLINE, T_limit=TWO_T_MAX)

        tau_grid = kgl_1600["tau_grid"]
        M_nodes = kgl_1600["M_node_list"]
        # Verify trace == 1 and det > 0 everywhere on [0, tau_max]
        traces = M_nodes[:, 0, 0] + M_nodes[:, 1, 1]
        dets = M_nodes[:, 0, 0] * M_nodes[:, 1, 1] - M_nodes[:, 0, 1] ** 2
        max_trace_err = float(np.max(np.abs(traces - 1.0)))
        min_det = float(np.min(dets))
        max_m12 = float(np.max(np.abs(M_nodes[:, 0, 1])))

        # Sample M_chi(t) onto exact uniform trace-clock values t in [0, 2.5]
        # (and record the corresponding Krein coordinate r(t))
        r_grid = kgl_1600["r_grid"]
        m_samples_t: List[Dict[str, object]] = []
        for t_val in t_sample_grid:
            m11_t = float(np.interp(t_val, tau_grid, M_nodes[:, 0, 0]))
            m12_t = float(np.interp(t_val, tau_grid, M_nodes[:, 0, 1]))
            m22_t = float(np.interp(t_val, tau_grid, M_nodes[:, 1, 1]))
            # Renormalize trace after linear interpolation? Wait: linear interp of trace-1 matrices preserves trace==1!
            tr_t = m11_t + m22_t
            det_t = m11_t * m22_t - m12_t ** 2
            r_t = float(np.interp(t_val, tau_grid, r_grid))
            m_samples_t.append({
                "t": t_val,
                "r_krein": r_t,
                "m11": m11_t,
                "m12": m12_t,
                "m22": m22_t,
                "trace": tr_t,
                "det": det_t,
            })

        print(
            f"  KGL N=1600: max_prime={kgl_1600['max_prime_power_used']}, "
            f"min_eig(I+K)={kgl_1600['min_eig_HN']:.4f}, res={kgl_1600['res_full']:.2e}, "
            f"min_det(M)={min_det:.6f}, max|m12|={max_m12:.6f}, tau(L)={tau_grid[-1]:.4f}"
        )

        # -----------------------------------------------------------------
        # 3. Post-Hoc Transfer Matrix & Scattering Verification vs T_chi
        # -----------------------------------------------------------------
        z_test = np.array([1.2 + 0.5j, 2.3 + 0.4j, -3.1 + 0.7j, 5.0 + 1.2j, 0.8 + 0.0j, -4.5 + 0.0j])
        u_1600 = kgl_1600["r_grid"]
        u_800 = kgl_800["r_grid"]
        E_kgl_1600 = np.exp(-1j * R_MAX * z_test / 2.0) * (
            1.0 + np.sum(kgl_1600["wN"][None, :] * kgl_1600["g_L"][None, :] * np.exp(1j * z_test[:, None] * u_1600[None, :]), axis=1)
        )
        E_kgl_800 = np.exp(-1j * R_MAX * z_test / 2.0) * (
            1.0 + np.sum(kgl_800["wN"][None, :] * kgl_800["g_L"][None, :] * np.exp(1j * z_test[:, None] * u_800[None, :]), axis=1)
        )
        Y_1600, E_ode_1600, m_ode_1600 = propagate_canonical_ode(
            kgl_1600["M_mid_list"], kgl_1600["dt_list"], kgl_1600["Phi_L"], z_test
        )
        Y_800, E_ode_800, m_ode_800 = propagate_canonical_ode(
            kgl_800["M_mid_list"], kgl_800["dt_list"], kgl_800["Phi_L"], z_test
        )

        E_kgl_rich = (4.0 * E_kgl_1600 - E_kgl_800) / 3.0
        E_ode_rich = (4.0 * E_ode_1600 - E_ode_800) / 3.0
        ode_vs_kgl_1600 = float(np.max(np.abs(E_kgl_1600 - E_ode_1600) / np.abs(E_kgl_1600)))
        ode_vs_kgl_rich = float(np.max(np.abs(E_kgl_rich - E_ode_rich) / np.abs(E_kgl_rich)))

        # Verify symplectic J-unitarity on R (indices 4, 5) and det(Y)==1
        J_mat = np.array([[0.0, -1.0], [1.0, 0.0]], dtype=complex)
        det_Y_err = float(np.max([abs(np.linalg.det(Y_1600[i]) - 1.0) for i in range(len(z_test))]))
        J_unitary_err_R = float(np.max([
            np.linalg.norm(Y_1600[i].conj().T @ J_mat @ Y_1600[i] - J_mat) for i in (4, 5)
        ]))
        # Check HB ratio |E^#(z)/E(z)| < 1 and Im(m_ode(z)) > 0 on C_+ (indices 0..3)
        E_conj_z = np.exp(-1j * R_MAX * np.conj(z_test[:4]) / 2.0) * (
            1.0 + np.sum(kgl_1600["wN"][None, :] * kgl_1600["g_L"][None, :] * np.exp(1j * np.conj(z_test[:4])[:, None] * u_1600[None, :]), axis=1)
        )
        _, E_ode_conj_z, _ = propagate_canonical_ode(
            kgl_1600["M_mid_list"], kgl_1600["dt_list"], kgl_1600["Phi_L"], np.conj(z_test[:4])
        )
        hb_ratios_ode = [float(abs(np.conj(E_ode_conj_z[i]) / E_ode_1600[i])) for i in range(4)]
        im_m_ode = [float(m_ode_1600[i].imag) for i in range(4)]

        # Finite-band comparison with the Toeplitz quadratic form; its Weil term uses reflected f.
        # Test 3 smooth C_c^2([0, L]) probes f(u) = sin^2(pi*u/L) * exp(-i*lam0*u) across negative/positive bands
        w16 = kgl_1600["wN"]
        K16 = kgl_1600["K_matrix"]
        x_spec = np.linspace(-80.0, 80.0, 1601)
        dx_spec = x_spec[1] - x_spec[0]
        _, E_ode_spec_1600, _ = propagate_canonical_ode(
            kgl_1600["M_mid_list"], kgl_1600["dt_list"], kgl_1600["Phi_L"], x_spec
        )
        _, E_ode_spec_800, _ = propagate_canonical_ode(
            kgl_800["M_mid_list"], kgl_800["dt_list"], kgl_800["Phi_L"], x_spec
        )
        E_ode_spec_rich = (4.0 * E_ode_spec_1600 - E_ode_spec_800) / 3.0

        scatter_probes = []
        max_scatter_err_rich = 0.0
        max_scatter_err_1600 = 0.0
        for lam0 in (-1.5, 0.0, 2.3):
            f_probe = (np.sin(np.pi * u_1600 / R_MAX) ** 2) * np.exp(-1j * lam0 * u_1600)
            quad_form_kgl = float(np.real(np.sum(w16 * np.conj(f_probe) * (f_probe + K16 @ (w16 * f_probe)))))
            f_hat_spec = np.sum((w16 * f_probe)[None, :] * np.exp(1j * x_spec[:, None] * u_1600[None, :]), axis=1)
            sp_1600 = float(np.sum(np.abs(f_hat_spec) ** 2 / (np.abs(E_ode_spec_1600) ** 2)) * dx_spec / (2 * math.pi))
            sp_rich = float(np.sum(np.abs(f_hat_spec) ** 2 / (np.abs(E_ode_spec_rich) ** 2)) * dx_spec / (2 * math.pi))
            err_16 = abs(sp_1600 - quad_form_kgl) / quad_form_kgl
            err_ri = abs(sp_rich - quad_form_kgl) / quad_form_kgl
            max_scatter_err_1600 = max(max_scatter_err_1600, err_16)
            max_scatter_err_rich = max(max_scatter_err_rich, err_ri)
            scatter_probes.append({
                "lam0": lam0,
                "T_chi_parseval_quad_form": quad_form_kgl,
                "ode_spectral_integral_N1600": sp_1600,
                "ode_spectral_integral_rich": sp_rich,
                "rel_err_N1600": err_16,
                "rel_err_rich": err_ri,
            })

        # Windowed inverse-Fourier recovery of smoothed accelerant (k * w_sig)(u) from 1/|E_ODE(T, x)|^2 - 1
        # using Gaussian spectral window exp(-x^2/(2*sig^2)) with sig = 12.0 (tail at |x|=80 is e^{-22} < 1e-9)
        sig_w = 12.0
        w_gauss_freq = np.exp(-0.5 * (x_spec / sig_w) ** 2)
        u_inv = np.array([0.0, 0.5, 1.0, 1.8, 2.5, 3.6])
        density_diff = (1.0 / (np.abs(E_ode_spec_rich) ** 2)) - 1.0
        k_win_ode = np.sum((density_diff * w_gauss_freq)[None, :] * np.exp(-1j * u_inv[:, None] * x_spec[None, :]), axis=1) * dx_spec / (2 * math.pi)
        # Direct arithmetic convolution (k_{chi,delta} * w_sig_space)(u) over u_lag in [-R_MAX, R_MAX]
        from scipy.interpolate import CubicSpline
        u_full_lags = np.concatenate([-u_1600[::-1], u_1600[1:]])
        k_full_lags = np.concatenate([np.conj(kgl_1600["k_pos"][::-1]), kgl_1600["k_pos"][1:]])
        cs_k_re = CubicSpline(u_full_lags, k_full_lags.real)
        cs_k_im = CubicSpline(u_full_lags, k_full_lags.imag)
        y_conv = np.linspace(-0.7, 0.7, 561)
        dy_conv = y_conv[1] - y_conv[0]
        w_space = (sig_w / math.sqrt(2 * math.pi)) * np.exp(-0.5 * (sig_w * y_conv) ** 2)
        w_space /= np.sum(w_space) * dy_conv
        k_win_arith = np.zeros(len(u_inv), dtype=complex)
        for idx_u, u0 in enumerate(u_inv):
            lags = u0 - y_conv
            k_lags = cs_k_re(lags) + 1j * cs_k_im(lags)
            k_win_arith[idx_u] = np.sum(k_lags * w_space) * dy_conv
        inv_fourier_err = float(np.max(np.abs(k_win_ode - k_win_arith)))

        print(
            f"  ODE vs KGL err(N=1600)={ode_vs_kgl_1600:.2e}, err(Rich)={ode_vs_kgl_rich:.2e}; "
            f"max_scatter_err(Rich)={max_scatter_err_rich:.2e}, win_inv_Fourier_err={inv_fourier_err:.2e}"
        )

        # -----------------------------------------------------------------
        # 4. Suzuki's Meromorphic Inner Function Theta_{chi,omega}(z)
        # -----------------------------------------------------------------
        theta_checks = verify_suzuki_inner_function(spec)
        for wk, wv in theta_checks.items():
            print(
                f"  Theta ({wk}): max|Theta(C_+)|={wv['max_abs_on_C_plus']:.6f} (<1: {wv['strictly_contractive_on_C_plus']}), "
                f"max||Theta(R)|-1|={wv['max_abs_unit_circle_err_on_R']:.2e}"
            )

        # Package JSON-serializable report for character
        report["characters"][name] = {
            "q": spec.q,
            "a": spec.a,
            "is_real": spec.is_real,
            "screw_function_Psi": {
                "hermitian_symmetry_err": hermitian_err,
                "screw_gram_min_eig_on_m2p5_2p5": min_eig_G,
                "k_from_Psi_integral_identity_err": psi_to_k_err,
                "samples": [
                    {"t": float(tv), "re": float(pv.real), "im": float(pv.imag)}
                    for tv, pv in zip(psi_sample_grid, psi_vals)
                ],
            },
            "kgl_reconstruction": {
                "L_krein_max": R_MAX,
                "N_grid": 1600,
                "max_prime_power_used": kgl_1600["max_prime_power_used"],
                "tau_trace_clock_max": float(tau_grid[-1]),
                "min_eig_I_plus_K": kgl_1600["min_eig_HN"],
                "max_eig_I_plus_K": kgl_1600["max_eig_HN"],
                "full_fredholm_rel_residual": kgl_1600["res_full"],
                "sl2_Phi_det_err_max": kgl_1600["sl2_err_max"],
                "hamiltonian_max_trace_err": max_trace_err,
                "hamiltonian_min_det": min_det,
                "hamiltonian_max_abs_m12": max_m12,
                "kgl_checkpoints": kgl_1600["checkpoint_residuals"],
                "M_chi_samples_on_t_0_2p5": m_samples_t,
            },
            "scattering_and_transfer_verification": {
                "ode_vs_kgl_rel_err_N1600": ode_vs_kgl_1600,
                "ode_vs_kgl_rel_err_richardson": ode_vs_kgl_rich,
                "det_Y_unit_err": det_Y_err,
                "J_unitary_err_on_R": J_unitary_err_R,
                "hb_ratios_on_C_plus_max": max(hb_ratios_ode),
                "weyl_im_m_on_C_plus_min": min(im_m_ode),
                "scatter_probes": scatter_probes,
                "scattering_rel_err_N1600": max_scatter_err_1600,
                "scattering_rel_err_rich": max_scatter_err_rich,
                "windowed_accelerant_inverse_fourier_max_err": inv_fourier_err,
            },
            "suzuki_inner_function_Theta": theta_checks,
        }

    report["runtime_seconds"] = round(time.time() - t_start, 3)

    # Hard assertions required by specification
    for name in TARGET_CHARACTERS:
        ch = report["characters"][name]
        kr = ch["kgl_reconstruction"]
        sv = ch["scattering_and_transfer_verification"]
        assert kr["max_prime_power_used"] <= math.floor(math.exp(TWO_T_MAX))
        assert kr["full_fredholm_rel_residual"] < 1e-10
        assert kr["min_eig_I_plus_K"] > 0.99
        assert kr["hamiltonian_max_trace_err"] < 1e-12
        assert kr["hamiltonian_min_det"] >= 0.0
        assert ch["screw_function_Psi"]["screw_gram_min_eig_on_m2p5_2p5"] >= -1e-12
        assert ch["screw_function_Psi"]["k_from_Psi_integral_identity_err"] < 1e-9
        assert sv["ode_vs_kgl_rel_err_richardson"] < 1e-7
        assert sv["scattering_rel_err_rich"] < 1e-5
        for wkey, wval in ch["suzuki_inner_function_Theta"].items():
            assert wval["strictly_contractive_on_C_plus"]
            assert wval["unimodular_on_R"]

    out_path = OUT_DIR / "canonical_hamiltonians.json"
    report["numerical_scope"] = "Finite-window calculations for the smoothed KGL model. Its Toeplitz measure has a continuous background and smoothed reflected atoms. Equality with the target inverse-system Weyl function is unproved."
    out_path.write_text(json.dumps(report, indent=2))
    print(f"\nSaved {out_path} in {report['runtime_seconds']}s — ALL CHECKS PASSED.")
    return report


if __name__ == "__main__":
    run_full_verification()
