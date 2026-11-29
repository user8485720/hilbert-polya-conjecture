#!/usr/bin/env python3
"""
Module 16: Concrete Standard-L^2 Dirac and Supersymmetric Witten-Schrodinger
Hamiltonians on L^2((0, infinity), ds).

Transforms the weighted canonical system J * y'(t) = -z * M_chi(t) * y(t)
reconstructed purely from prime powers p^r <= P and Gamma'/Gamma (Module 06)
into:
  - An explicit self-adjoint 1D Dirac operator
        H_{Dirac, chi} = -J * d/ds + V_chi(s),   Psi_2(0) = 0,
    on ordinary unweighted L^2((0, infinity), ds; C^2) via the exact
    Iwasawa-Kulish-Sklyanin SL(2,R) + SO(2) gauge transformation;
  - Exact Witten supersymmetric partner Schrodinger operators
        S_chi^+- = -d^2/ds^2 + U_chi^+- (s),   U_chi^+- = w_chi^2 +- w'_chi,
    on L^2((0, infinity), ds) when chi is real (broken by p=2 chiral mass
    v_{1, chi} != 0 for complex chi_5^(1));
  - Causal prime light-cone locality s > 0.5 * (log(p^k) - delta);
  - Soliton blow-up mechanism at finite s_c(delta_0) when a synthetic off-line
    Krein ghost pair gamma_0 +- i*delta_0 is injected, prevented globally by
    Alpoge's positive-definite Rallis-Theta shield I + K_{chi, r} > 0;
  - Confining semiclassical Schrodinger operator -d^2/ds^2 + 16*pi^2*q^{-2}*e^{4s}
    recovering Riemann-von Mangoldt smooth levels and prime-modulated
    Borg-Marchenko eigenvalue flow toward the true fluctuating zeros.

ANTI-CIRCULARITY:
  All potential reconstructions, KGL solves, and Sturm-Liouville flows use
  STRICTLY prime powers p^r <= P, character values chi(p^r), and Gamma'/Gamma.
  Exact L-function zeros are evaluated ONLY inside posthoc_validate_zeros()
  strictly after all operators and eigenvalues have been computed.
"""

from __future__ import annotations

import os

# Prevent multithreaded macOS Accelerate / OpenBLAS segfaults on Cholesky / eigh.
os.environ.setdefault("VECLIB_MAXIMUM_THREADS", "1")
os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
os.environ.setdefault("OMP_NUM_THREADS", "1")

import json
import math
import sys
import time
from pathlib import Path
from typing import Dict, List, Tuple

import numpy as np
from numpy.polynomial.legendre import leggauss
from scipy.interpolate import CubicSpline
from scipy.linalg import eig, solve_triangular, toeplitz
from scipy.optimize import brentq

ROOT_DIR = Path(__file__).resolve().parent.parent
SHARED_DIR = ROOT_DIR / "00_shared_spec"
MOD06_DIR = ROOT_DIR / "06_canonical_dirac_hamiltonians"
for _p in (SHARED_DIR, MOD06_DIR):
    if str(_p) not in sys.path:
        sys.path.insert(0, str(_p))

import canonical_hamiltonian_kgl as kgl  # noqa: E402
import conventions as conv  # noqa: E402

OUT_DIR = Path(__file__).resolve().parent
TARGET_CHARACTERS = ("zeta", "chi_m4", "chi_5_1")
J_MAT = np.array([[0.0, -1.0], [1.0, 0.0]], dtype=float)
J_MAT_C = J_MAT.astype(complex)


# =============================================================================
# PART A: IWASAWA-KULISH-SKLYANIN GAUGE & UNWEIGHTED L^2 DIRAC / WITTEN SUSY
# =============================================================================

def compute_iwasawa_dirac_gauge(
    spec: conv.CharacterSpec,
    kgl_res: Dict[str, object],
    delta: float = kgl.DELTA_BSPLINE,
) -> Dict[str, object]:
    """
    Apply the exact Iwasawa SL(2, R) + SO(2) gauge transformation to the
    trace-normalized canonical Hamiltonian M_chi(t) from KGL reconstruction:
      1. s(t) = int_0^t sqrt(det M_chi(tau)) d tau  (equals r_KGL / 2)
      2. M_tilde(s) = det(M_chi)^{-1/2} M_chi(t(s)),  det M_tilde == 1
      3. a(s) = sqrt(m_tilde_11), b(s) = m_tilde_12,
         R_chi(s) = [[a, b/a], [0, 1/a]], R^T R = M_tilde
      4. V_0(s) = J R'(s) R(s)^{-1} = [[0, a'/a], [a'/a, b' - 2*b*a'/a]]
      5. theta'(s) = 0.5 * tr V_0(s), theta(0) = 0,
         V_chi(s) = exp(theta J) (V_0 - 0.5 tr(V_0) I) exp(-theta J)
                  = v_{1, chi}(s) sigma_z + v_{2, chi}(s) sigma_x.
    """
    r_grid: np.ndarray = kgl_res["r_grid"]
    tau_grid: np.ndarray = kgl_res["tau_grid"]
    M_nodes: np.ndarray = kgl_res["M_node_list"]
    gammas: np.ndarray = kgl_res["gammas"]
    N = int(kgl_res["N"])
    s_grid = 0.5 * r_grid
    ds = float(s_grid[1] - s_grid[0])

    # 1. Optical-depth coordinate s(t) via spline integration of sqrt(det M_chi(t))
    dets = np.maximum(1e-30, M_nodes[:, 0, 0] * M_nodes[:, 1, 1] - M_nodes[:, 0, 1] ** 2)
    sqrt_dets = np.sqrt(dets)
    cs_sqrt_det = CubicSpline(tau_grid, sqrt_dets)
    cs_s_antideriv = cs_sqrt_det.antiderivative()
    s_from_tau = cs_s_antideriv(tau_grid)
    s_vs_half_r_err = float(np.max(np.abs(s_from_tau - s_grid)))

    # 2. Unimodular metric M_tilde(s) = det(M)^{-1/2} * M
    M_tilde = M_nodes / sqrt_dets[:, None, None]
    dets_tilde = M_tilde[:, 0, 0] * M_tilde[:, 1, 1] - M_tilde[:, 0, 1] ** 2
    max_det_tilde_err = float(np.max(np.abs(dets_tilde - 1.0)))

    # 3. Iwasawa SL(2, R) factor R_chi(s) = [[a, b/a], [0, 1/a]]
    a_arr = np.sqrt(M_tilde[:, 0, 0])
    b_arr = np.zeros_like(a_arr) if spec.is_real else M_tilde[:, 0, 1].copy()

    # For complex characters (chi_5_1), b(s) == 0 strictly for r <= log(2) - delta
    # (i.e. s <= 0.5*(log(2) - delta)). Build piecewise spline respecting p=2 causality.
    cs_a = CubicSpline(s_grid, a_arr)
    da_arr = cs_a(s_grid, 1)
    dda_arr = cs_a(s_grid, 2)

    s2_horizon = 0.5 * (math.log(2.0) - delta)
    if spec.is_real:
        b_arr[:] = 0.0
        db_arr = np.zeros_like(a_arr)
        cs_b_post = None
        idx_s2 = N
    else:
        idx_s2 = int(np.searchsorted(s_grid, s2_horizon, side="right")) - 1
        b_arr[: idx_s2 + 1] = 0.0
        cs_b_post = CubicSpline(
            s_grid[idx_s2:], b_arr[idx_s2:], bc_type=((1, 0.0), "not-a-knot")
        )
        db_arr = np.zeros_like(a_arr)
        db_arr[idx_s2:] = cs_b_post(s_grid[idx_s2:], 1)

    def eval_a_b(s_vals: np.ndarray) -> Tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray]:
        s_vals = np.asarray(s_vals, dtype=float)
        a_v = cs_a(s_vals)
        da_v = cs_a(s_vals, 1)
        if spec.is_real or cs_b_post is None:
            z0 = np.zeros_like(a_v)
            return a_v, da_v, z0, z0
        s_cut = float(s_grid[idx_s2])
        mask = s_vals > s_cut
        b_v = np.zeros_like(a_v)
        db_v = np.zeros_like(a_v)
        if np.any(mask):
            b_v[mask] = cs_b_post(s_vals[mask])
            db_v[mask] = cs_b_post(s_vals[mask], 1)
        return a_v, da_v, b_v, db_v

    # 4. Compute exact SO(2) gauge rotation theta_chi(s) with theta'(s) = 0.5 * tr(V_0)
    # Use 8-point Gauss-Legendre integration strictly inside each [s_k, s_{k+1}]
    # so theta_chi'(s) = 0.5*(b' - 2*b*a'/a) has zero spline-knot smoothing artifact.
    gl_x, gl_w = leggauss(8)
    theta_arr = np.zeros(N + 1, dtype=float)
    if not spec.is_real:
        for k in range(N):
            s_a, s_b = float(s_grid[k]), float(s_grid[k + 1])
            s_pts = 0.5 * (s_a + s_b) + 0.5 * (s_b - s_a) * gl_x
            av, dav, bv, dbv = eval_a_b(s_pts)
            thp_pts = 0.5 * (dbv - 2.0 * bv * dav / av)
            theta_arr[k + 1] = theta_arr[k] + 0.5 * (s_b - s_a) * float(np.dot(thp_pts, gl_w))

    # Build piecewise cubic Hermite / spline for theta inside each interval [s_k, s_{k+1}]
    # Note: inside each [s_k, s_{k+1}], integrating theta_p exactly on GL nodes gives exact values.
    theta_p_arr = 0.5 * (db_arr - 2.0 * b_arr * da_arr / a_arr)

    # 5. Traceless symmetric Dirac potential V_chi(s) = v_1(s)*sigma_z + v_2(s)*sigma_x
    v1_arr = -theta_p_arr * np.cos(2.0 * theta_arr) - (da_arr / a_arr) * np.sin(2.0 * theta_arr)
    v2_arr = -theta_p_arr * np.sin(2.0 * theta_arr) + (da_arr / a_arr) * np.cos(2.0 * theta_arr)
    if spec.is_real:
        # Guarantee exact floating-point zero when b === 0, theta === 0
        v1_arr = np.zeros_like(v2_arr)

    V_mats = np.zeros((N + 1, 2, 2), dtype=float)
    V_mats[:, 0, 0] = v1_arr
    V_mats[:, 0, 1] = v2_arr
    V_mats[:, 1, 0] = v2_arr
    V_mats[:, 1, 1] = -v1_arr

    max_trace_V = float(np.max(np.abs(V_mats[:, 0, 0] + V_mats[:, 1, 1])))
    max_sym_err_V = float(np.max(np.abs(V_mats - np.transpose(V_mats, (0, 2, 1)))))

    # Witten superpotential w_chi(s) = 0.5 * d/ds log(m_tilde_11) = a'/a
    # and supersymmetric Schrodinger potentials U_chi^+- = w_chi^2 +- w'_chi
    w_arr = da_arr / a_arr
    wp_arr = dda_arr / a_arr - w_arr ** 2
    U_plus = w_arr ** 2 + wp_arr
    U_minus = w_arr ** 2 - wp_arr

    # Cross-check against KGL causal potential 2*beta(2s)*sigma_z + 2*alpha(2s)*sigma_x
    v1_kgl = 2.0 * gammas.imag
    v2_kgl = 2.0 * gammas.real
    # Also check midpoint log-derivative (log a_{k+1} - log a_k)/ds vs (alpha_k + alpha_{k+1})
    w_mid_iwasawa = (np.log(a_arr[1:]) - np.log(a_arr[:-1])) / ds
    w_mid_kgl = gammas[:-1].real + gammas[1:].real
    max_mid_w_diff = float(np.max(np.abs(w_mid_iwasawa - w_mid_kgl))) if spec.is_real else float(
        np.max(np.abs(v2_arr - v2_kgl))
    )

    # Complex chiral-mass turn-on diagnostics for chi_5_1
    pre_p2_mask = s_grid < s2_horizon - 1e-12
    post_p2_mask = s_grid > s2_horizon + 1e-12
    max_abs_v1_pre_p2 = float(np.max(np.abs(v1_arr[pre_p2_mask])))
    max_abs_v1_post_p2 = float(np.max(np.abs(v1_arr[post_p2_mask])))
    post_indices = np.where(post_p2_mask & (np.abs(v1_arr) > 1e-13))[0]
    first_nonzero_s_v1 = float(s_grid[post_indices[0]]) if len(post_indices) > 0 else None

    return {
        "spec": spec,
        "N": N,
        "s_grid": s_grid,
        "ds": ds,
        "tau_grid": tau_grid,
        "s_from_tau": s_from_tau,
        "s_vs_half_r_err": s_vs_half_r_err,
        "M_tilde": M_tilde,
        "max_det_tilde_err": max_det_tilde_err,
        "a_arr": a_arr,
        "b_arr": b_arr,
        "da_arr": da_arr,
        "db_arr": db_arr,
        "theta_arr": theta_arr,
        "theta_p_arr": theta_p_arr,
        "v1_arr": v1_arr,
        "v2_arr": v2_arr,
        "v1_kgl": v1_kgl,
        "v2_kgl": v2_kgl,
        "V_mats": V_mats,
        "w_arr": w_arr,
        "wp_arr": wp_arr,
        "U_plus": U_plus,
        "U_minus": U_minus,
        "max_trace_V": max_trace_V,
        "max_sym_err_V": max_sym_err_V,
        "max_abs_v1": float(np.max(np.abs(v1_arr))),
        "max_abs_v2": float(np.max(np.abs(v2_arr))),
        "max_v1_vs_kgl": float(np.max(np.abs(v1_arr - v1_kgl))),
        "max_v2_vs_kgl": float(np.max(np.abs(v2_arr - v2_kgl))),
        "max_mid_w_diff": max_mid_w_diff,
        "s2_horizon": s2_horizon,
        "max_abs_v1_pre_p2": max_abs_v1_pre_p2,
        "max_abs_v1_post_p2": max_abs_v1_post_p2,
        "first_nonzero_s_v1": first_nonzero_s_v1,
        "eval_a_b": eval_a_b,
        "idx_s2": idx_s2,
    }


def verify_unitary_ode_equivalence(
    gauge: Dict[str, object],
    kgl_res: Dict[str, object],
    z_tests: Tuple[complex, ...] = (1.5 + 0j, 6.2 + 0.3j, 14.1347 + 0j),
    n_substeps: int = 4,
) -> Dict[str, object]:
    """
    Verify exact unitary ODE equivalence between:
      - Canonical ODE: J * y'(t) = -z * M_chi(t) * y(t)
        (equivalently J * dy/ds = -z * M_tilde(s) * y(t(s)))
      - Dirac ODE:    -J * Psi'(s) + V_chi(s) * Psi(s) = z * Psi(s)
    with initial condition y(0) = Psi(0) = (1, 0)^T at complex test points z.

    Uses fixed 4-substep RK4 strictly within each spline interval [s_k, s_{k+1}]
    so no step ever jumps across a C^2 spline knot, and evaluates theta(s)
    by integrating theta'(s) consistently with the RK4 stage points.
    """
    spec: conv.CharacterSpec = gauge["spec"]
    s_grid: np.ndarray = gauge["s_grid"]
    ds: float = float(gauge["ds"])
    N: int = int(gauge["N"])
    eval_a_b = gauge["eval_a_b"]
    theta_arr: np.ndarray = gauge["theta_arr"]

    h = ds / n_substeps
    # Precompute all subgrid points for vectorized evaluation across N intervals
    # Shape: (N, n_substeps) for stage endpoints and midpoints
    k_idx = np.arange(N)[:, None]
    j_idx = np.arange(n_substeps)[None, :]
    s0 = s_grid[k_idx] + j_idx * h
    sm = s0 + 0.5 * h
    s1 = s0 + h

    # Evaluate a, da, b, db at s0, sm, s1 (and sub-Gauss points to track theta exactly)
    a0, da0, b0, db0 = eval_a_b(s0)
    am, dam, bm, dbm = eval_a_b(sm)
    a1, da1, b1, db1 = eval_a_b(s1)

    thp0 = 0.5 * (db0 - 2.0 * b0 * da0 / a0)
    thpm = 0.5 * (dbm - 2.0 * bm * dam / am)
    thp1 = 0.5 * (db1 - 2.0 * b1 * da1 / a1)

    # Exact Simpson/RK4 theta at substep nodes starting from theta_arr[k]
    th0 = np.zeros((N, n_substeps), dtype=float)
    thm = np.zeros((N, n_substeps), dtype=float)
    th1 = np.zeros((N, n_substeps), dtype=float)
    if not spec.is_real:
        gl_x, gl_w = leggauss(6)
        for j in range(n_substeps):
            if j == 0:
                th0[:, 0] = theta_arr[:-1]
            else:
                th0[:, j] = th1[:, j - 1]
            # Midpoint half-step theta
            s_half = 0.5 * (s0[:, j] + sm[:, j])[:, None] + 0.25 * h * gl_x[None, :]
            ah, dah, bh, dbh = eval_a_b(s_half)
            thph = 0.5 * (dbh - 2.0 * bh * dah / ah)
            thm[:, j] = th0[:, j] + 0.25 * h * (thph @ gl_w)
            # Full substep theta
            s_full = 0.5 * (s0[:, j] + s1[:, j])[:, None] + 0.5 * h * gl_x[None, :]
            af, daf, bf, dbf = eval_a_b(s_full)
            thpf = 0.5 * (dbf - 2.0 * bf * daf / af)
            th1[:, j] = th0[:, j] + 0.5 * h * (thpf @ gl_w)

    def build_V_and_Mt(av, dav, bv, thv, thpv):
        c2 = np.cos(2.0 * thv)
        s2v = np.sin(2.0 * thv)
        v1 = -thpv * c2 - (dav / av) * s2v
        v2 = -thpv * s2v + (dav / av) * c2
        V = np.zeros(av.shape + (2, 2), dtype=complex)
        V[..., 0, 0] = v1
        V[..., 0, 1] = v2
        V[..., 1, 0] = v2
        V[..., 1, 1] = -v1

        Mt = np.zeros(av.shape + (2, 2), dtype=complex)
        Mt[..., 0, 0] = av ** 2
        Mt[..., 0, 1] = bv
        Mt[..., 1, 0] = bv
        Mt[..., 1, 1] = (1.0 + bv ** 2) / (av ** 2)
        return V, Mt

    V0, Mt0 = build_V_and_Mt(a0, da0, b0, th0, thp0)
    Vm, Mtm = build_V_and_Mt(am, dam, bm, thm, thpm)
    V1, Mt1 = build_V_and_Mt(a1, da1, b1, th1, thp1)

    I2 = np.eye(2, dtype=complex)
    per_z: List[Dict[str, object]] = []
    max_rel_all = 0.0
    max_norm_err_all = 0.0
    max_l2_int_err_all = 0.0
    max_kgl_ode_diff = 0.0

    # Also compare endpoint against KGL discrete canonical ODE propagator
    Y_kgl, _, _ = kgl.propagate_canonical_ode(
        kgl_res["M_mid_list"], kgl_res["dt_list"], kgl_res["Phi_L"], np.array(z_tests, dtype=complex)
    )

    for idx_z, z in enumerate(z_tests):
        psi = np.array([1.0 + 0j, 0.0 + 0j])
        y = np.array([1.0 + 0j, 0.0 + 0j])
        psi_nodes = np.zeros((N + 1, 2), dtype=complex)
        y_nodes = np.zeros((N + 1, 2), dtype=complex)
        psi_nodes[0] = psi
        y_nodes[0] = y

        for k in range(N):
            for j in range(n_substeps):
                # RK4 for Psi' = J * (z*I - V(s)) * Psi
                A0 = J_MAT_C @ (z * I2 - V0[k, j])
                Am = J_MAT_C @ (z * I2 - Vm[k, j])
                A1 = J_MAT_C @ (z * I2 - V1[k, j])
                k1p = A0 @ psi
                k2p = Am @ (psi + 0.5 * h * k1p)
                k3p = Am @ (psi + 0.5 * h * k2p)
                k4p = A1 @ (psi + h * k3p)
                psi = psi + (h / 6.0) * (k1p + 2.0 * k2p + 2.0 * k3p + k4p)

                # RK4 for y' = z * J * M_tilde(s) * y
                B0 = z * (J_MAT_C @ Mt0[k, j])
                Bm = z * (J_MAT_C @ Mtm[k, j])
                B1 = z * (J_MAT_C @ Mt1[k, j])
                k1y = B0 @ y
                k2y = Bm @ (y + 0.5 * h * k1y)
                k3y = Bm @ (y + 0.5 * h * k2y)
                k4y = B1 @ (y + h * k3y)
                y = y + (h / 6.0) * (k1y + 2.0 * k2y + 2.0 * k3y + k4y)

            psi_nodes[k + 1] = psi
            y_nodes[k + 1] = y

        # Exact unitary gauge map Psi_mapped(s) = exp(theta(s)*J) * R(s) * y(s)
        a_n = gauge["a_arr"]
        b_n = gauge["b_arr"]
        th_n = theta_arr
        c_n, s_n = np.cos(th_n), np.sin(th_n)

        R_y0 = a_n * y_nodes[:, 0] + (b_n / a_n) * y_nodes[:, 1]
        R_y1 = (1.0 / a_n) * y_nodes[:, 1]
        psi_mapped = np.column_stack([c_n * R_y0 - s_n * R_y1, s_n * R_y0 + c_n * R_y1])

        rel_errs = np.linalg.norm(psi_nodes - psi_mapped, axis=1) / np.linalg.norm(psi_nodes, axis=1)
        max_rel_z = float(np.max(rel_errs))

        # Pointwise norm preservation: ||Psi(s)||_2^2 == y(s)^* M_tilde(s) y(s)
        norm_psi_sq = np.sum(np.abs(psi_nodes) ** 2, axis=1)
        Mt_nodes = gauge["M_tilde"]
        norm_y_sq = np.real(np.einsum("ni,nij,nj->n", np.conj(y_nodes), Mt_nodes.astype(complex), y_nodes))
        max_norm_err_z = float(np.max(np.abs(norm_psi_sq - norm_y_sq) / norm_psi_sq))

        # Integrated L^2 norm preservation: int |Psi(s)|^2 ds == int y(t)^* M_chi(t) y(t) dt
        l2_psi = float(np.trapezoid(norm_psi_sq, s_grid))
        # Using dt = tr(M_tilde) * ds and M_chi(t) dt = M_tilde(s) ds
        l2_y = float(np.trapezoid(norm_y_sq, s_grid))
        l2_int_err_z = abs(l2_psi - l2_y) / l2_psi

        # Endpoint comparison vs discrete KGL canonical propagator
        y_kgl_end = Y_kgl[idx_z, :, 0]
        R_end = np.array([[a_n[-1], b_n[-1] / a_n[-1]], [0.0, 1.0 / a_n[-1]]], dtype=complex)
        U_end = np.array([[c_n[-1], -s_n[-1]], [s_n[-1], c_n[-1]]], dtype=complex)
        psi_kgl_end = U_end @ (R_end @ y_kgl_end)
        kgl_diff_z = float(np.linalg.norm(psi_nodes[-1] - psi_kgl_end) / np.linalg.norm(psi_nodes[-1]))

        max_rel_all = max(max_rel_all, max_rel_z)
        max_norm_err_all = max(max_norm_err_all, max_norm_err_z)
        max_l2_int_err_all = max(max_l2_int_err_all, l2_int_err_z)
        max_kgl_ode_diff = max(max_kgl_ode_diff, kgl_diff_z)

        per_z.append({
            "z": [float(z.real), float(z.imag)],
            "max_rel_err": max_rel_z,
            "max_pointwise_norm_rel_err": max_norm_err_z,
            "l2_integral_norm_rel_err": l2_int_err_z,
            "l2_norm_sq": l2_psi,
            "endpoint_psi": [[float(psi_nodes[-1, 0].real), float(psi_nodes[-1, 0].imag)],
                             [float(psi_nodes[-1, 1].real), float(psi_nodes[-1, 1].imag)]],
            "endpoint_vs_discrete_kgl_N1600_rel_diff": kgl_diff_z,
        })

    return {
        "max_rel_err": max_rel_all,
        "max_pointwise_norm_rel_err": max_norm_err_all,
        "max_l2_integral_norm_rel_err": max_l2_int_err_all,
        "max_endpoint_vs_discrete_kgl_N1600_rel_diff": max_kgl_ode_diff,
        "per_z": per_z,
    }


# =============================================================================
# PART B: CAUSAL PRIME LIGHT-CONE LOCALITY PROOF
# =============================================================================

def kgl_accelerant_with_prime_cutoff(
    spec: conv.CharacterSpec,
    xs: np.ndarray,
    P_cutoff: int,
    delta: float = kgl.DELTA_BSPLINE,
    T_limit: float = kgl.TWO_T_MAX,
) -> Tuple[np.ndarray, int]:
    """
    Evaluate arithmetic KGL accelerant k_{chi, delta}^{(P)}(x) using ONLY
    prime powers p^r <= P_cutoff (and Gamma'/Gamma), sharing the exact
    archimedean baseline of Module 06.
    """
    # Compute full archimedean baseline cleanly once by subtracting full prime sum,
    # or directly via P_cutoff=1 baseline + prime powers <= P_cutoff.
    # Doing P_cutoff=0 directly from kgl logic ensures exact separation:
    import mpmath as mp

    mp.mp.dps = 30
    xs = np.asarray(xs, dtype=float)
    if np.max(np.abs(xs)) + delta > T_limit + 1e-12:
        raise ValueError("x + delta exceeds T_limit!")

    a = spec.a
    q = spec.q
    h = delta / 2.0
    B0 = kgl.eval_bspline_cubic(-xs, delta)
    res = B0 * math.log(q / math.pi)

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
        for k_pt in knots_base:
            for pt in (x + k_pt, -x + k_pt):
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
            num = 2.0 * B0[idx] - kgl.eval_bspline_cubic(pts - x, delta) - kgl.eval_bspline_cubic(-pts - x, delta)
            den = 1.0 - np.exp(-2.0 * pts)
            vals = (num / den) * np.exp(-(0.5 + a) * pts)
            total_i += 0.5 * (b0 - a0) * float(np.dot(vals, gl_w))
        rem[idx] = total_i

    arch += rem
    res = res.astype(complex) + arch

    if q == 1:
        pole = np.zeros(len(xs), dtype=float)
        for seg in range(-2, 2):
            a_seg = xs + seg * h
            b_seg = xs + (seg + 1) * h
            pts = 0.5 * (a_seg + b_seg)[:, None] + 0.5 * h * gl_n[None, :]
            Bp = kgl.eval_bspline_cubic(pts - xs[:, None], delta)
            pole += 0.5 * h * np.sum(Bp * 2.0 * np.cosh(pts / 2.0) * gl_w[None, :], axis=1)
        res += pole

    # Prime powers strictly <= min(P_cutoff, floor(exp(T_limit)))
    n_limit = min(int(P_cutoff), int(math.floor(math.exp(T_limit))))
    vm = conv.von_mangoldt_table(n_limit) if n_limit >= 2 else []
    for n, p in vm:
        xn = math.log(n)
        lam = math.log(p)
        c = complex(conv.mp_chi_val(spec, n))
        if c != 0:
            res -= (lam / math.sqrt(n)) * (
                c * kgl.eval_bspline_cubic(xn - xs, delta)
                + np.conj(c) * kgl.eval_bspline_cubic(-xn - xs, delta)
            )
    return res, len(vm)


def solve_causal_potential_from_accelerant(
    k_pos: np.ndarray,
    L: float,
    N: int,
    is_real: bool = True,
) -> Dict[str, object]:
    """
    Solve the KGL Cholesky-Schur sweep causally outward on [0, L] as far as
    I + K_{chi, r} remains strictly positive definite (up to M_pd <= N).
    For full prime-power cutoffs (P=148), M_pd == N across the entire domain;
    for truncated prime cutoffs P < 148 on q=1 (zeta), the uncanceled s=1 pole
    limits strict positive definiteness to r < r_pd_breakdown(P) (which always
    strictly exceeds the prime light-cone horizon log(n_next) - delta).
    """
    dr = L / N
    ds = 0.5 * dr
    r_grid = np.linspace(0.0, L, N + 1)
    s_grid = 0.5 * r_grid

    k_pos = k_pos.copy()
    k_pos[0] = complex(k_pos[0].real, 0.0)
    if is_real:
        k_pos = k_pos.real.astype(complex)

    K = toeplitz(k_pos, np.conj(k_pos))
    w0 = np.ones(N + 1) * dr
    w0[0] *= 0.5
    sw0 = np.sqrt(w0)
    H0 = np.eye(N + 1) + (sw0[:, None] * K * sw0[None, :])
    H0 = 0.5 * (H0 + H0.conj().T)

    # Determine maximal positive-definite prefix M_pd via Cholesky binary search
    def is_pd(M: int) -> bool:
        try:
            np.linalg.cholesky(H0[: M + 1, : M + 1])
            return True
        except np.linalg.LinAlgError:
            return False

    if is_pd(N):
        M_pd = N
        r_pd_breakdown = None
    else:
        lo, hi = 1, N
        while lo + 1 < hi:
            mid = (lo + hi) // 2
            if is_pd(mid):
                lo = mid
            else:
                hi = mid
        M_pd = lo
        r_pd_breakdown = float(r_grid[hi])

    H_pd = H0[: M_pd + 1, : M_pd + 1]
    Lchol = np.linalg.cholesky(H_pd)
    y = solve_triangular(Lchol, -sw0[: M_pd + 1] * k_pos[: M_pd + 1], lower=True)
    gammas = np.full(N + 1, np.nan + 0j, dtype=complex)
    gammas[0] = -k_pos[0]
    diagL = np.diag(Lchol)
    gammas[1 : M_pd + 1] = ((y[1:] / np.conj(diagL[1:])) / sw0[1 : M_pd + 1]) / (
        0.5 + 0.5 / (np.abs(diagL[1:]) ** 2)
    )

    # Reconstruct Phi_chi(r) -> a(s) causally on [0, M_pd]
    Phi = np.eye(2, dtype=float)
    a_arr = np.full(N + 1, np.nan, dtype=float)
    a_arr[0] = 1.0
    for M in range(M_pd):
        g_mid = 0.5 * (gammas[M] + gammas[M + 1])
        al, be = float(g_mid.real), float(g_mid.imag)
        Q = np.array([[al, -be], [-be, -al]], dtype=float)
        lam = math.hypot(al, be)
        if lam * dr < 1e-12:
            step = np.eye(2) + Q * dr
        else:
            step = math.cosh(lam * dr) * np.eye(2) + (math.sinh(lam * dr) / lam) * Q
        Phi = step @ Phi
        H_node = Phi.T @ Phi
        a_arr[M + 1] = math.sqrt(float(H_node[0, 0]))

    v2_kgl = 2.0 * gammas.real
    v1_kgl = 2.0 * gammas.imag
    w_mid_iwasawa = np.full(N, np.nan, dtype=float)
    w_mid_iwasawa[:M_pd] = (np.log(a_arr[1 : M_pd + 1]) - np.log(a_arr[:M_pd])) / ds

    return {
        "r_grid": r_grid,
        "s_grid": s_grid,
        "M_pd": M_pd,
        "r_pd_breakdown": r_pd_breakdown,
        "s_pd_breakdown": 0.5 * r_pd_breakdown if r_pd_breakdown is not None else None,
        "gammas": gammas,
        "v1_kgl": v1_kgl,
        "v2_kgl": v2_kgl,
        "a_arr": a_arr,
        "w_mid_iwasawa": w_mid_iwasawa,
    }


def run_part_b_causal_locality(
    L: float = kgl.R_MAX,
    N: int = 1600,
    delta: float = kgl.DELTA_BSPLINE,
    T_limit: float = kgl.TWO_T_MAX,
) -> Dict[str, object]:
    """
    Demonstrate causal prime light-cone locality for zeta:
      Reconstruct V_zeta^{(P)}(s) at cutoffs P in {1, 2, 3, 4, 5, 13, 148}
      and verify V_zeta^{(P1)}(s) == V_zeta^{(P2)}(s) to < 1e-14 inside each
      causal horizon s < 0.5 * (log(n_next) - delta).
    """
    spec = conv.CHARACTERS["zeta"]
    cutoffs = [1, 2, 3, 4, 5, 13, 148]
    diffs = np.linspace(0.0, L, N + 1)

    # Evaluate archimedean baseline once (P=1 has zero primes!)
    k_arch, n_zero = kgl_accelerant_with_prime_cutoff(spec, diffs, P_cutoff=1, delta=delta, T_limit=T_limit)
    assert n_zero == 0

    vm_all = conv.von_mangoldt_table(148)
    potentials: Dict[int, Dict[str, object]] = {}
    for P in cutoffs:
        k_p = k_arch.copy()
        for n, p in vm_all:
            if n > P:
                break
            xn = math.log(n)
            lam = math.log(p)
            k_p -= (lam / math.sqrt(n)) * (
                kgl.eval_bspline_cubic(xn - diffs, delta) + kgl.eval_bspline_cubic(-xn - diffs, delta)
            )
        potentials[P] = solve_causal_potential_from_accelerant(k_p, L=L, N=N, is_real=True)

    s_grid = potentials[148]["s_grid"]
    ds = float(s_grid[1] - s_grid[0])

    # Pairwise horizon checks against P=148 (and consecutive P1 -> P2)
    comparisons: List[Dict[str, object]] = []
    pairs = [(1, 148), (2, 148), (3, 148), (4, 148), (5, 148), (13, 148), (1, 2), (2, 3), (3, 4), (4, 5)]
    for P1, P2 in pairs:
        n_next = min(n for n, _ in vm_all if P1 < n <= P2)
        s_crit = 0.5 * (math.log(n_next) - delta)

        M_common = min(int(potentials[P1]["M_pd"]), int(potentials[P2]["M_pd"]))
        s_common = s_grid[: M_common + 1]
        dv_kgl = np.abs(potentials[P1]["v2_kgl"][: M_common + 1] - potentials[P2]["v2_kgl"][: M_common + 1])
        dw_mid = np.abs(potentials[P1]["w_mid_iwasawa"][:M_common] - potentials[P2]["w_mid_iwasawa"][:M_common])

        pre_mask_node = s_common <= s_crit + 1e-14
        pre_mask_mid = s_common[1:] <= s_crit + 1e-14
        max_err_pre_kgl = float(np.max(dv_kgl[pre_mask_node]))
        max_err_pre_iwasawa = float(np.max(dw_mid[pre_mask_mid]))

        emerge_idx = np.where(dv_kgl > 1e-13)[0]
        s_emerge = float(s_common[emerge_idx[0]]) if len(emerge_idx) > 0 else None
        idx_p05 = min(M_common, int(round((s_crit + 0.05) / ds)))
        idx_p25 = min(M_common, int(round((s_crit + 0.25) / ds)))

        comparisons.append({
            "P1": P1,
            "P2": P2,
            "n_next_prime_power": n_next,
            "s_horizon_exact": s_crit,
            "r_KGL_horizon_exact": 2.0 * s_crit,
            "M_common_pd": M_common,
            "s_common_pd_max": float(s_common[-1]),
            "max_diff_inside_horizon_kgl": max_err_pre_kgl,
            "max_diff_inside_horizon_iwasawa": max_err_pre_iwasawa,
            "s_emerge_observed": s_emerge,
            "s_emerge_minus_horizon": s_emerge - s_crit,
            "diff_at_horizon_plus_0p05": float(dv_kgl[idx_p05]),
            "diff_at_horizon_plus_0p25": float(dv_kgl[idx_p25]),
            "max_diff_on_common_pd_domain": float(np.max(dv_kgl)),
        })

    # Sample potential values at representative s within PD domain & record PD breakdown radii
    sample_s_targets = [0.0, 0.14, 0.25, 0.45, 0.70, 0.85, 1.00, 1.25, 1.50]
    cutoff_samples: Dict[str, object] = {}
    pd_horizons: List[Dict[str, object]] = []
    for P in cutoffs:
        M_pd = int(potentials[P]["M_pd"])
        pd_horizons.append({
            "P_cutoff": P,
            "M_pd": M_pd,
            "r_pd_breakdown": potentials[P]["r_pd_breakdown"],
            "s_pd_breakdown": potentials[P]["s_pd_breakdown"],
        })
        rows = []
        for st in sample_s_targets:
            idx = min(N, int(round(st / ds)))
            if idx <= M_pd:
                rows.append({
                    "s": float(s_grid[idx]),
                    "v2_zeta": float(potentials[P]["v2_kgl"][idx]),
                    "a_s": float(potentials[P]["a_arr"][idx]),
                })
        cutoff_samples[f"P_{P}"] = rows

    return {
        "cutoffs_evaluated": cutoffs,
        "delta": delta,
        "L_krein": L,
        "S_max": 0.5 * L,
        "pd_breakdown_by_cutoff": pd_horizons,
        "comparisons": comparisons,
        "cutoff_samples": cutoff_samples,
    }


# =============================================================================
# PART C: SOLITON BLOW-UP VS. ALPOGE'S RALLIS-THETA SHIELD
# =============================================================================

def run_part_c_soliton_vs_alpoge() -> Dict[str, object]:
    """
    Inject synthetic off-line Krein pairs gamma_0 +- i*delta_0
    (delta_0 in {0.15, 0.30, 0.50}, gamma_0 = 3.0) into K_{zeta, r}:
      - Single pair gamma_0 +- i*delta_0 (complex Hermitian perturbation)
      - Reality-preserving quartet +-gamma_0 +- i*delta_0 (real symmetric,
        exact Witten SUSY U^+- = w^2 +- w' up to blow-up)
    Compare against true prime-only zeta (Alpoge Rallis-Theta shield).
    """
    spec = conv.CHARACTERS["zeta"]
    T_lim = 8.0
    L = 7.6
    N = 520
    delta = kgl.DELTA_BSPLINE
    dr = L / N
    ds = 0.5 * dr
    r_grid = np.linspace(0.0, L, N + 1)

    res_true = kgl.solve_kgl_and_reconstruct_hamiltonian(spec, L=L, N=N, delta=delta, T_limit=T_lim)
    K_base = res_true["K_matrix"]
    k_base = res_true["k_pos"]

    def min_eig_at_M(K_mat: np.ndarray, M: int) -> float:
        w = np.ones(M + 1) * dr
        w[0] *= 0.5
        w[-1] *= 0.5
        sw = np.sqrt(w)
        H = np.eye(M + 1) + sw[:, None] * K_mat[: M + 1, : M + 1] * sw[None, :]
        H = 0.5 * (H + H.conj().T)
        return float(np.linalg.eigvalsh(H)[0])

    def gamma_at_M(K_mat: np.ndarray, k_vec: np.ndarray, M: int) -> complex:
        w = np.ones(M + 1) * dr
        w[0] *= 0.5
        w[-1] *= 0.5
        A = np.eye(M + 1) + K_mat[: M + 1, : M + 1] * w[None, :]
        g = np.linalg.solve(A, -k_vec[: M + 1])
        return complex(g[-1])

    # Track unperturbed true zeta min eigenvalue across r in [0.5, 7.6]
    true_checkpoints = []
    for r_cp in [0.5, 1.5, 2.5, 4.0, 5.5, 7.6]:
        M_cp = min(N, int(round(r_cp / dr)))
        true_checkpoints.append({
            "r": float(r_grid[M_cp]),
            "s": float(0.5 * r_grid[M_cp]),
            "min_eig_I_plus_K": min_eig_at_M(K_base, M_cp),
            "v2_true": float(2.0 * res_true["gammas"][M_cp].real),
        })

    def bhat_bspline(z: complex) -> complex:
        w = z * delta / 4.0
        if abs(w) < 1e-14:
            return 1.0 + 0j
        return (np.sin(w) / w) ** 4

    gamma0 = 3.0
    delta0_list = [0.15, 0.30, 0.50]
    modes_out: Dict[str, List[Dict[str, object]]] = {}

    for mode in ("single_pair", "quartet"):
        entries: List[Dict[str, object]] = []
        for d0 in delta0_list:
            zp = gamma0 + 1j * d0
            zm = gamma0 - 1j * d0
            bp = bhat_bspline(zp)
            bm = bhat_bspline(zm)
            dk = bp * np.exp(1j * zp * r_grid) + bm * np.exp(1j * zm * r_grid)
            if mode == "quartet":
                dk = dk + np.conj(dk)
            k_pert = k_base + dk
            K_pert = K_base + toeplitz(dk, np.conj(dk))
            if mode == "quartet":
                k_pert = k_pert.real.astype(complex)
                K_pert = K_pert.real.astype(complex)

            # Coarse scan every 15 steps to locate zero crossing, then refine
            M_coarse = list(range(15, N + 1, 15))
            if M_coarse[-1] != N:
                M_coarse.append(N)
            e_coarse = [min_eig_at_M(K_pert, M) for M in M_coarse]
            ic = next(i for i, e in enumerate(e_coarse) if e <= 0.0)
            M_lo = max(1, M_coarse[ic - 1] if ic > 0 else 1)
            M_hi = M_coarse[ic]
            M_fine = list(range(M_lo, M_hi + 1))
            e_fine = [min_eig_at_M(K_pert, M) for M in M_fine]
            jf = next(i for i, e in enumerate(e_fine) if e <= 0.0)
            Mc = M_fine[jf]

            e_prev, e_curr = e_fine[jf - 1], e_fine[jf]
            rc = float(r_grid[Mc - 1] + (r_grid[Mc] - r_grid[Mc - 1]) * e_prev / (e_prev - e_curr))
            sc = 0.5 * rc

            # Fine trace of lambda_min(r) across [0.2, L]
            eig_curve = []
            for M in range(15, N + 1, 20):
                eig_curve.append({"r": float(r_grid[M]), "s": float(0.5 * r_grid[M]), "min_eig": min_eig_at_M(K_pert, M)})

            # Reconstruct v2, w, U^+, U^- strictly on the left side s < s_c (and right side s > s_c)
            # without crossing the pole in finite-difference derivatives!
            left_indices = list(range(max(2, Mc - 8), Mc))
            right_indices = list(range(Mc, min(N, Mc + 8)))

            def eval_side(indices: List[int]) -> List[Dict[str, float]]:
                gs = np.array([gamma_at_M(K_pert, k_pert, M) for M in indices])
                s_pts = 0.5 * r_grid[indices]
                # For real quartet: v2 = 2*alpha = w, and U^+- = w^2 +- w'.
                # For complex single pair: 2*alpha is leading Re(2*gamma), and |2*gamma| blows up;
                # we track both v2_proxy = 2*alpha and |2*gamma| plus U_w^+- = w^2 +- w'.
                w_side = 2.0 * gs.real
                # One-sided / central finite difference strictly inside this side
                dw_side = np.gradient(w_side, ds, edge_order=2)
                Up_side = w_side ** 2 + dw_side
                Um_side = w_side ** 2 - dw_side
                out_rows = []
                for idx_l, M_l in enumerate(indices):
                    out_rows.append({
                        "r": float(r_grid[M_l]),
                        "s": float(s_pts[idx_l]),
                        "s_minus_sc": float(s_pts[idx_l] - sc),
                        "min_eig": min_eig_at_M(K_pert, M_l),
                        "alpha": float(gs[idx_l].real),
                        "beta": float(gs[idx_l].imag),
                        "w_or_2alpha": float(w_side[idx_l]),
                        "abs_2gamma": float(2.0 * abs(gs[idx_l])),
                        "U_plus": float(Up_side[idx_l]),
                        "U_minus": float(Um_side[idx_l]),
                    })
                return out_rows

            left_rows = eval_side(left_indices)
            right_rows = eval_side(right_indices)

            # Peak magnitudes near s_c
            max_abs_v2_near = max(
                max(abs(row["w_or_2alpha"]) for row in left_rows),
                max(abs(row["w_or_2alpha"]) for row in right_rows),
            )
            max_abs_U_near = max(
                max(max(abs(row["U_plus"]), abs(row["U_minus"])) for row in left_rows),
                max(max(abs(row["U_plus"]), abs(row["U_minus"])) for row in right_rows),
            )

            entries.append({
                "gamma0": gamma0,
                "delta0": d0,
                "r_c": rc,
                "s_c": sc,
                "min_eig_at_L": min_eig_at_M(K_pert, N),
                "min_eig_before_rc": e_prev,
                "min_eig_after_rc": e_curr,
                "max_abs_v2_near_sc": max_abs_v2_near,
                "max_abs_U_near_sc": max_abs_U_near,
                "left_approach_rows": left_rows[-4:],
                "right_exit_rows": right_rows[:4],
                "eig_curve_sample": eig_curve,
            })
        modes_out[mode] = entries

    return {
        "T_limit": T_lim,
        "L_krein": L,
        "N_grid": N,
        "max_prime_power_used": int(res_true["max_prime_power_used"]),
        "true_zeta_shield_checkpoints": true_checkpoints,
        "true_zeta_min_eig_at_L": float(res_true["min_eig_HN"]),
        "soliton_perturbations": modes_out,
    }


# =============================================================================
# PART D: CONFINING SEMICLASSICAL SCHRODINGER OPERATOR & PRIME FLOW
# =============================================================================

def phi_wkb_exact(gamma: float, q: int) -> float:
    """
    Exact closed-form WKB phase-space integral:
      (1/pi) int_0^{s_*(gamma)} sqrt(gamma^2 - 16*pi^2*q^{-2}*e^{4s}) ds
      = (gamma / (2*pi)) * [ log((1 + sqrt(1 - u0^2)) / u0) - sqrt(1 - u0^2) ],
    where u0 = 4*pi / (q * gamma) < 1.
    """
    u0 = 4.0 * math.pi / (q * gamma)
    if u0 >= 1.0:
        return 0.0
    rad = math.sqrt(1.0 - u0 * u0)
    return (gamma / (2.0 * math.pi)) * (math.log((1.0 + rad) / u0) - rad)


def phi_wkb_quad(gamma: float, q: int, n_gl: int = 128) -> float:
    """Direct quadrature of (1/pi) int_0^{s_*} sqrt(gamma^2 - 16*pi^2 q^{-2} e^{4s}) ds."""
    gamma0 = 4.0 * math.pi / q
    if gamma <= gamma0:
        return 0.0
    s_star = 0.5 * math.log(gamma / gamma0)
    xg, wg = leggauss(n_gl)
    t = 0.5 * (xg + 1.0)
    wt = 0.5 * wg
    # Square-root clustering s = s_star * (1 - t^2) removes turning-point singularity
    s_pts = s_star * (1.0 - t * t)
    ds_dt = 2.0 * s_star * t
    integrand = np.sqrt(np.maximum(0.0, gamma ** 2 - (gamma0 ** 2) * np.exp(4.0 * s_pts)))
    return float(np.sum(wt * integrand * ds_dt) / math.pi)


def chebyshev_lobatto_with_weights(N_ch: int, S_dom: float) -> Tuple[np.ndarray, np.ndarray, np.ndarray]:
    """Return Chebyshev-Lobatto grid s in [0, S_dom], Clenshaw-Curtis weights w_s, and D_s."""
    x = np.cos(math.pi * np.arange(N_ch + 1) / N_ch)
    c = np.ones(N_ch + 1)
    c[0] = 2.0
    c[-1] = 2.0
    c = c * ((-1.0) ** np.arange(N_ch + 1))
    X = np.tile(x, (N_ch + 1, 1))
    dX = X - X.T
    D = np.outer(c, 1.0 / c) / (dX + np.eye(N_ch + 1))
    D = D - np.diag(np.sum(D, axis=1))

    theta = math.pi * np.arange(N_ch + 1) / N_ch
    w = np.zeros(N_ch + 1)
    ii = np.arange(1, N_ch)
    v = np.ones(N_ch - 1)
    if N_ch % 2 == 0:
        w[0] = 1.0 / (N_ch ** 2 - 1)
        w[-1] = w[0]
        for k in range(1, N_ch // 2):
            v -= 2.0 * np.cos(2 * k * theta[ii]) / (4 * k * k - 1)
        v -= np.cos(N_ch * theta[ii]) / (N_ch ** 2 - 1)
    else:
        w[0] = 1.0 / (N_ch ** 2)
        w[-1] = w[0]
        for k in range(1, (N_ch - 1) // 2 + 1):
            v -= 2.0 * np.cos(2 * k * theta[ii]) / (4 * k * k - 1)
    w[ii] = 2.0 * v / N_ch

    s_grid = 0.5 * S_dom * (1.0 + x)
    w_s = 0.5 * S_dom * w
    D_s = (2.0 / S_dom) * D
    return s_grid, w_s, D_s


def solve_sturm_liouville_neumann(
    U_pot: np.ndarray,
    D_s: np.ndarray,
    D2_s: np.ndarray,
    n_eigs: int = 12,
) -> Tuple[np.ndarray, np.ndarray]:
    """
    Solve -psi''(s) + U(s) psi(s) = gamma^2 psi(s) on [0, S_dom] with
    Neumann BC psi'(0) = 0 (at index N_ch) and Dirichlet decay psi(S_dom) = 0
    (at index 0). Returns (gammas, full_eigenvectors).
    """
    N_ch = len(U_pot) - 1
    H_full = -D2_s + np.diag(U_pot)
    elim = -D_s[N_ch, 1:N_ch] / D_s[N_ch, N_ch]
    H_red = H_full[1:N_ch, 1:N_ch] + np.outer(H_full[1:N_ch, N_ch], elim)
    ev, vecs = eig(H_red)
    mask = (np.abs(ev.imag) < 1e-6) & (ev.real > 0.0)
    idx = np.argsort(ev.real[mask])
    evals = ev.real[mask][idx][:n_eigs]
    V_int = vecs[:, mask][:, idx][:, :n_eigs].real
    V_full = np.zeros((N_ch + 1, len(evals)))
    V_full[1:N_ch, :] = V_int
    V_full[N_ch, :] = elim @ V_int
    return np.sqrt(evals), V_full


def run_part_d_semiclassical_confining() -> Dict[str, object]:
    """
    1. Verify closed-form WKB integral vs direct quadrature to < 1e-12 for q=1, 4.
    2. Diagonalize -d^2/ds^2 + 16*pi^2*q^{-2}*e^{4s} (Neumann BC at s=0) via
       Chebyshev spectral collocation, recovering Riemann-von Mangoldt smooth levels.
    3. Verify analytical Abel-inverted prime potential delta U_Abel^{(P)}(s).
    4. Construct non-circular Borg-Marchenko / Gel'fand-Levitan prime-modulated
       perturbation delta U_primes^{(P)}(s) for zeta across P in {1,2,3,5,13,47,148},
       demonstrating eigenvalue flow from smooth RvM levels toward true zeros.
    """
    # 1. WKB phase-space integral verification
    wkb_checks: List[Dict[str, float]] = []
    max_wkb_err = 0.0
    for q in (1, 4):
        for gamma in (14.134725, 25.0, 50.0, 100.0, 500.0):
            ex = phi_wkb_exact(gamma, q)
            qd = phi_wkb_quad(gamma, q)
            asymp = (gamma / (2.0 * math.pi)) * math.log(q * gamma / (2.0 * math.pi * math.e))
            err = abs(ex - qd)
            max_wkb_err = max(max_wkb_err, err)
            wkb_checks.append({
                "q": q,
                "gamma": gamma,
                "phi_wkb_exact": ex,
                "phi_wkb_quad": qd,
                "abs_err": err,
                "rvm_main_term": asymp,
                "exact_minus_main_term": ex - asymp,
            })

    # 2. Pure Neumann Chebyshev collocation for q=1 (zeta) and q=4 (chi_m4)
    N_ch = 200
    neumann_results: Dict[str, object] = {}
    for label, q, S_dom in (("zeta_q1", 1, 1.35), ("chi_m4_q4", 4, 1.85)):
        s_c, w_s, D_s = chebyshev_lobatto_with_weights(N_ch, S_dom)
        D2_s = D_s @ D_s
        U0 = (16.0 * (math.pi ** 2) / (q ** 2)) * np.exp(4.0 * s_c)
        g_neu, _ = solve_sturm_liouville_neumann(U0, D_s, D2_s, n_eigs=12)
        rows = []
        for n in range(12):
            gn = float(g_neu[n])
            phi_n = phi_wkb_exact(gn, q)
            rows.append({
                "n": n,
                "gamma_SL_neumann": gn,
                "phi_wkb": phi_n,
                "phi_wkb_minus_n": phi_n - n,
            })
        neumann_results[label] = {
            "q": q,
            "S_dom": S_dom,
            "N_cheb": N_ch,
            "levels": rows,
            "asymptotic_maslov_offset": float(np.mean([r["phi_wkb_minus_n"] for r in rows[4:]])),
        }

    # 3. Verify exact Abel inversion forward identity on P=5 for zeta
    s_c, w_s, D_s = chebyshev_lobatto_with_weights(N_ch, 1.35)
    D2_s = D_s @ D_s
    gamma0 = 4.0 * math.pi
    U0 = (gamma0 ** 2) * np.exp(4.0 * s_c)
    vm_all = conv.von_mangoldt_table(200)
    xg64, wg64 = leggauss(64)
    t_q = 0.5 * (xg64 + 1.0)
    w_q = 0.5 * wg64

    def prime_S_taper(g: float, P: int) -> float:
        if P < 2:
            return 0.0
        L_P = math.log(P + 0.5)
        return -sum(
            (math.cos(0.5 * math.pi * math.log(n) / L_P) ** 2)
            * (math.log(p) / (math.sqrt(n) * math.log(n)))
            * math.sin(g * math.log(n))
            for n, p in vm_all
            if n <= P
        ) / math.pi

    def prime_dS_taper(g: float, P: int) -> float:
        if P < 2:
            return 0.0
        L_P = math.log(P + 0.5)
        return -sum(
            (math.cos(0.5 * math.pi * math.log(n) / L_P) ** 2)
            * (math.log(p) / math.sqrt(n))
            * math.cos(g * math.log(n))
            for n, p in vm_all
            if n <= P
        ) / math.pi

    def eval_dU_abel(s_pts: np.ndarray, P: int) -> np.ndarray:
        gs_arr = gamma0 * np.exp(2.0 * s_pts)
        dU = np.zeros_like(s_pts)
        for idx, gs in enumerate(gs_arr):
            if gs <= gamma0 + 1e-12:
                continue
            rad = math.sqrt(gs ** 2 - gamma0 ** 2)
            gam = np.sqrt(gamma0 ** 2 + (gs ** 2 - gamma0 ** 2) * (1.0 - t_q ** 2))
            u_r = np.clip((gam - gamma0) / 1.2, 0.0, 1.0)
            r_val = u_r ** 3 * (10.0 - 15.0 * u_r + 6.0 * u_r ** 2)
            dr_val = np.where((gam > gamma0) & (gam < gamma0 + 1.2), 30.0 * u_r ** 2 * (1.0 - u_r) ** 2 / 1.2, 0.0)
            sp = np.array([prime_S_taper(float(gv), P) for gv in gam])
            sp_p = np.array([prime_dS_taper(float(gv), P) for gv in gam])
            deriv = dr_val * sp + r_val * sp_p
            dU[idx] = -8.0 * (gs ** 2) * rad * float(np.sum(w_q * (deriv / gam)))
        return dU

    abel_checks = []
    for g_test in (14.1347, 21.0220, 25.0109, 30.4249):
        s_star = 0.5 * math.log(g_test / gamma0)
        s_pts = s_star * (1.0 - t_q ** 2)
        ds_dt = 2.0 * s_star * t_q
        dU_pts = eval_dU_abel(s_pts, P=5)
        denom = np.sqrt(np.maximum(1e-30, g_test ** 2 - (gamma0 ** 2) * np.exp(4.0 * s_pts)))
        dN_wkb = -float(np.sum(w_q * (dU_pts / denom) * ds_dt)) / (2.0 * math.pi)
        s5_exact = prime_S_taper(g_test, P=5)
        abel_checks.append({
            "gamma": g_test,
            "dN_WKB_from_Abel_dU": dN_wkb,
            "S_5_tapered": s5_exact,
            "abs_err": abs(dN_wkb - s5_exact),
        })

    # 4. Non-circular prime-modulated Borg-Marchenko / Gel'fand-Levitan eigenvalue flow
    def N_bar_zeta(g: float) -> float:
        return (g / (2.0 * math.pi)) * math.log(g / (2.0 * math.pi * math.e)) + 7.0 / 8.0

    K_track = 8
    # Smooth Riemann-von Mangoldt levels (purely from N_bar_zeta, zero primes!)
    rvm_levels = [
        float(brentq(lambda g: N_bar_zeta(g) - (k + 0.5), 5.0, 100.0))
        for k in range(K_track)
    ]

    flow_cutoffs = [1, 2, 3, 5, 13, 47, 148]
    flow_records: List[Dict[str, object]] = []
    U_cur = U0.copy()
    U_arch_only = None

    for P in flow_cutoffs:
        for _ in range(12):
            gk, Vk = solve_sturm_liouville_neumann(U_cur, D_s, D2_s, n_eigs=K_track)
            Psi2 = np.zeros((N_ch + 1, K_track))
            for m in range(K_track):
                nrm2 = float(np.sum(w_s * (Vk[:, m] ** 2)))
                Psi2[:, m] = (Vk[:, m] ** 2) / nrm2
            A_gram = (Psi2 * w_s[:, None]).T @ Psi2
            dE = np.zeros(K_track)
            for k in range(K_track):
                g = float(gk[k])
                res_N = (N_bar_zeta(g) + prime_S_taper(g, P)) - (k + 0.5)
                rho_bar = math.log(g / (2.0 * math.pi)) / (2.0 * math.pi)
                dS = prime_dS_taper(g, P)
                rho_eff = max(0.10, rho_bar + dS)
                dg = float(np.clip(-res_N / rho_eff, -0.5, 0.5))
                dE[k] = 2.0 * g * dg
            c = np.linalg.solve(A_gram + 1e-4 * np.eye(K_track), dE)
            U_cur = U_cur + 0.5 * (Psi2 @ c)

        gk_final, _ = solve_sturm_liouville_neumann(U_cur, D_s, D2_s, n_eigs=K_track)
        if P == 1:
            U_arch_only = U_cur.copy()
        dU_primes = U_cur - (U_arch_only if U_arch_only is not None else U0)
        flow_records.append({
            "P_cutoff": P,
            "num_prime_powers": len([1 for n, _ in vm_all if n <= P]),
            "eigenvalues": [float(x) for x in gk_final[:K_track]],
            "max_rel_dU_primes_over_U0": float(np.max(np.abs(dU_primes) / U0)),
            "l2_norm_dU_primes": float(math.sqrt(float(np.sum(w_s * (dU_primes ** 2))))),
            "dist_to_RvM_mean": float(np.mean(np.abs(gk_final[:K_track] - np.array(rvm_levels)))),
        })

    return {
        "wkb_phase_space_checks": wkb_checks,
        "max_wkb_quad_err": max_wkb_err,
        "neumann_sturm_liouville": neumann_results,
        "abel_inversion_forward_checks": abel_checks,
        "rvm_smooth_levels_q1": rvm_levels,
        "prime_eigenvalue_flow_q1": flow_records,
    }


# =============================================================================
# STRICTLY SEPARATED POST-HOC VALIDATION AGAINST L-FUNCTION ZEROS
# =============================================================================

def posthoc_validate_zeros(part_d_res: Dict[str, object]) -> Dict[str, object]:
    """
    STRICTLY POST-HOC VALIDATION ONLY:
    Compute the first 8 exact zeros of xi_zeta(z) and xi_{chi_{-4}}(z) via
    conv.find_l_zeros after ALL operators and eigenvalues have been solved,
    and measure convergence of Part D's prime-only eigenvalue flow toward them.
    """
    true_zeta = [float(z) for z in conv.find_l_zeros(conv.CHARACTERS["zeta"], 1.0, 50.0, step=0.1, dps=35)[:8]]
    true_m4 = [float(z) for z in conv.find_l_zeros(conv.CHARACTERS["chi_m4"], 1.0, 30.0, step=0.1, dps=35)[:8]]

    tz_arr = np.array(true_zeta)
    flow_errors = []
    for rec in part_d_res["prime_eigenvalue_flow_q1"]:
        eigs = np.array(rec["eigenvalues"])
        abs_errs = np.abs(eigs - tz_arr)
        rec["mean_abs_err_vs_true_zeros"] = float(np.mean(abs_errs))
        rec["max_abs_err_vs_true_zeros"] = float(np.max(abs_errs))
        rec["per_level_err_vs_true_zeros"] = [float(x) for x in abs_errs]
        flow_errors.append({
            "P_cutoff": rec["P_cutoff"],
            "mean_abs_err": float(np.mean(abs_errs)),
            "max_abs_err": float(np.max(abs_errs)),
        })

    return {
        "true_zeta_first_8": true_zeta,
        "true_chi_m4_first_8": true_m4,
        "zeta_flow_error_summary": flow_errors,
    }


# =============================================================================
# MAIN DRIVER
# =============================================================================

def main() -> None:
    t0 = time.time()
    print("=" * 72)
    print("Module 16: Concrete Standard-L^2 Dirac & Witten-Schrodinger Hamiltonians")
    print("=" * 72)

    # -------------------------------------------------------------------------
    # PART A: Iwasawa-Kulish-Sklyanin Gauge & Unitary ODE Equivalence
    # -------------------------------------------------------------------------
    part_a: Dict[str, object] = {}
    sample_s_grid = [0.0, 0.10, 0.14, 0.16, 0.25, 0.50, 0.75, 1.00, 1.50, 2.00, 2.30]

    for name in TARGET_CHARACTERS:
        spec = conv.CHARACTERS[name]
        print(f"\n[Part A] Reconstructing & gauging {name} (q={spec.q}, a={spec.a}, real={spec.is_real})...")
        kgl_res = kgl.solve_kgl_and_reconstruct_hamiltonian(
            spec, L=kgl.R_MAX, N=1600, delta=kgl.DELTA_BSPLINE, T_limit=kgl.TWO_T_MAX
        )
        gauge = compute_iwasawa_dirac_gauge(spec, kgl_res, delta=kgl.DELTA_BSPLINE)
        ode_eq = verify_unitary_ode_equivalence(gauge, kgl_res)

        s_grid = gauge["s_grid"]
        ds = float(gauge["ds"])
        samples = []
        for sv in sample_s_grid:
            idx = min(int(gauge["N"]), int(round(sv / ds)))
            samples.append({
                "s": float(s_grid[idx]),
                "r_KGL": float(2.0 * s_grid[idx]),
                "t_trace": float(gauge["tau_grid"][idx]),
                "a": float(gauge["a_arr"][idx]),
                "b": float(gauge["b_arr"][idx]),
                "theta": float(gauge["theta_arr"][idx]),
                "v1_dirac": float(gauge["v1_arr"][idx]),
                "v2_dirac": float(gauge["v2_arr"][idx]),
                "w_witten": float(gauge["w_arr"][idx]),
                "U_plus": float(gauge["U_plus"][idx]),
                "U_minus": float(gauge["U_minus"][idx]),
            })

        print(
            f"  max|det(M_tilde)-1|={gauge['max_det_tilde_err']:.2e}, "
            f"max|tr(V)|={gauge['max_trace_V']:.2e}, "
            f"||V-V^T||_inf={gauge['max_sym_err_V']:.2e}, "
            f"||v1||_inf={gauge['max_abs_v1']:.6f}"
        )
        print(
            f"  ODE equiv max_rel_err={ode_eq['max_rel_err']:.2e}, "
            f"norm_err={ode_eq['max_pointwise_norm_rel_err']:.2e}, "
            f"L2_int_err={ode_eq['max_l2_integral_norm_rel_err']:.2e}"
        )
        if name == "chi_5_1":
            print(
                f"  chi_5_1 chiral mass v1 turn-on: s2={gauge['s2_horizon']:.6f}, "
                f"max|v1(s<s2)|={gauge['max_abs_v1_pre_p2']:.2e}, "
                f"first_nonzero_s={gauge['first_nonzero_s_v1']:.6f}, "
                f"max|v1(s>s2)|={gauge['max_abs_v1_post_p2']:.6f}"
            )

        part_a[name] = {
            "q": spec.q,
            "a": spec.a,
            "is_real": spec.is_real,
            "max_prime_power_used": int(kgl_res["max_prime_power_used"]),
            "L_krein": float(kgl_res["L"]),
            "S_max": float(s_grid[-1]),
            "T_trace_max": float(gauge["tau_grid"][-1]),
            "s_vs_half_r_max_err": gauge["s_vs_half_r_err"],
            "max_det_M_tilde_minus_1": gauge["max_det_tilde_err"],
            "max_trace_V": gauge["max_trace_V"],
            "max_sym_err_V": gauge["max_sym_err_V"],
            "max_abs_v1": gauge["max_abs_v1"],
            "max_abs_v2": gauge["max_abs_v2"],
            "max_v1_vs_kgl": gauge["max_v1_vs_kgl"],
            "max_v2_vs_kgl": gauge["max_v2_vs_kgl"],
            "max_mid_w_diff_iwasawa_vs_kgl": gauge["max_mid_w_diff"],
            "s2_p2_horizon": gauge["s2_horizon"],
            "max_abs_v1_pre_p2": gauge["max_abs_v1_pre_p2"],
            "max_abs_v1_post_p2": gauge["max_abs_v1_post_p2"],
            "first_nonzero_s_v1": gauge["first_nonzero_s_v1"],
            "min_U_plus": float(np.min(gauge["U_plus"])),
            "max_U_plus": float(np.max(gauge["U_plus"])),
            "min_U_minus": float(np.min(gauge["U_minus"])),
            "max_U_minus": float(np.max(gauge["U_minus"])),
            "unitary_ode_equivalence": ode_eq,
            "samples": samples,
        }

    # -------------------------------------------------------------------------
    # PART B: Causal Prime Light-Cone Locality
    # -------------------------------------------------------------------------
    print("\n[Part B] Verifying causal prime light-cone locality for zeta...")
    part_b = run_part_b_causal_locality()
    for cmp_row in part_b["comparisons"][:6]:
        print(
            f"  P1={cmp_row['P1']:3d} vs P2={cmp_row['P2']:3d} (n_next={cmp_row['n_next_prime_power']:2d}): "
            f"s_horiz={cmp_row['s_horizon_exact']:.6f}, "
            f"pre_err_kgl={cmp_row['max_diff_inside_horizon_kgl']:.2e}, "
            f"pre_err_iw={cmp_row['max_diff_inside_horizon_iwasawa']:.2e}, "
            f"s_emerge={cmp_row['s_emerge_observed']:.6f}"
        )

    # -------------------------------------------------------------------------
    # PART C: Soliton Blow-Up vs Alpoge Rallis-Theta Shield
    # -------------------------------------------------------------------------
    print("\n[Part C] Running off-line Krein ghost soliton blow-up vs Alpoge shield...")
    part_c = run_part_c_soliton_vs_alpoge()
    print(f"  True zeta shield min_eig(I+K) at L=7.6: {part_c['true_zeta_min_eig_at_L']:.8f}")
    for m_name, rows in part_c["soliton_perturbations"].items():
        for row in rows:
            print(
                f"  {m_name:11s} delta0={row['delta0']:.2f}: "
                f"r_c={row['r_c']:.5f}, s_c={row['s_c']:.5f}, "
                f"max|v2|={row['max_abs_v2_near_sc']:.1f}, max|U|={row['max_abs_U_near_sc']:.1f}"
            )

    # -------------------------------------------------------------------------
    # PART D: Confining Semiclassical Schrodinger Operator & Prime Flow
    # -------------------------------------------------------------------------
    print("\n[Part D] Solving confining -d^2/ds^2 + 16*pi^2*q^{-2}*e^{4s} & prime flow...")
    part_d = run_part_d_semiclassical_confining()
    print(f"  Max WKB quadrature vs closed-form error: {part_d['max_wkb_quad_err']:.2e}")
    print(
        "  Max Abel-inversion forward check error: "
        f"{max(x['abs_err'] for x in part_d['abel_inversion_forward_checks']):.2e}"
    )

    # -------------------------------------------------------------------------
    # STRICTLY POST-HOC VALIDATION
    # -------------------------------------------------------------------------
    posthoc = posthoc_validate_zeros(part_d)
    for row in posthoc["zeta_flow_error_summary"]:
        print(
            f"  Prime flow P={row['P_cutoff']:3d}: "
            f"mean|gamma_SL - gamma_true|={row['mean_abs_err']:.5f}, "
            f"max_err={row['max_abs_err']:.5f}"
        )

    # -------------------------------------------------------------------------
    # HARD ASSERTIONS
    # -------------------------------------------------------------------------
    for name in TARGET_CHARACTERS:
        pa = part_a[name]
        assert pa["max_det_M_tilde_minus_1"] < 1e-14
        assert pa["max_trace_V"] < 1e-14
        assert pa["max_sym_err_V"] < 1e-14
        assert pa["unitary_ode_equivalence"]["max_rel_err"] < 1e-8
        assert pa["unitary_ode_equivalence"]["max_pointwise_norm_rel_err"] < 1e-8
        assert pa["unitary_ode_equivalence"]["max_l2_integral_norm_rel_err"] < 1e-8
        if conv.CHARACTERS[name].is_real:
            assert pa["max_abs_v1"] == 0.0
        else:
            assert pa["max_abs_v1_pre_p2"] == 0.0
            assert pa["max_abs_v1_post_p2"] > 0.5

    for cmp_row in part_b["comparisons"]:
        assert cmp_row["max_diff_inside_horizon_kgl"] < 1e-14
        assert cmp_row["max_diff_inside_horizon_iwasawa"] < 1e-14
        assert cmp_row["s_emerge_observed"] > cmp_row["s_horizon_exact"]
        assert cmp_row["s_emerge_minus_horizon"] < 0.01

    assert part_c["true_zeta_min_eig_at_L"] > 0.99
    for m_name, rows in part_c["soliton_perturbations"].items():
        for row in rows:
            assert row["min_eig_at_L"] < 0.0
            assert row["max_abs_v2_near_sc"] > 100.0
            assert row["max_abs_U_near_sc"] > 1e4

    assert part_d["max_wkb_quad_err"] < 1e-12
    assert posthoc["zeta_flow_error_summary"][-1]["mean_abs_err"] < 0.005

    report = {
        "conventions": {
            "dirac_operator": "H_{Dirac, chi} = -J * d/ds + V_chi(s) on L^2((0, inf), ds; C^2), Psi_2(0) = 0",
            "J_matrix": [[0, -1], [1, 0]],
            "spectral_variable": "s = 1/2 + i*z",
            "optical_depth": "s(t) = int_0^t sqrt(det M_chi(tau)) d tau = 0.5 * r_KGL",
            "witten_susy": "For real chi: v_1 == 0, v_2 = w_chi, H_Dirac^2 = diag(-d^2/ds^2 + U_+, -d^2/ds^2 + U_-)",
        },
        "part_a_l2_dirac_and_susy": part_a,
        "part_b_causal_locality": part_b,
        "part_c_soliton_vs_alpoge": part_c,
        "part_d_semiclassical_confining": part_d,
        "posthoc_validation": posthoc,
        "runtime_seconds": round(time.time() - t0, 3),
    }

    out_path = OUT_DIR / "concrete_l2_results.json"
    out_path.write_text(json.dumps(report, indent=2, allow_nan=False))
    print(f"\nSaved {out_path} in {report['runtime_seconds']}s — ALL ASSERTIONS PASSED.")


if __name__ == "__main__":
    main()
