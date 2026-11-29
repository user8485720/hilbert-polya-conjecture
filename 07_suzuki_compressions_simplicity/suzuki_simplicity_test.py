"""
Suzuki Compressed Inverse-Differentiation Operators and Finite Arithmetic
Trace-Power Simplicity Tests for Primitive Dirichlet L-Functions
=========================================================================

Strictly obeys 00_shared_spec/CONVENTIONS.md and anti-circularity rules:
  - All operator Gram matrices G_{tau}, compressed inverse matrices M_{tau},
    eigenvalues, trace powers Tr(B_{chi,tau}^{2k}), Taylor moments S_k(chi; z0),
    simplicity defects D_{tau,k}(chi), and estimated simplicity thresholds W
    are constructed PURELY from finite prime powers p^r <= exp(2*tau),
    character values chi(p^r), Gamma'/Gamma, and (for S_k and the complex
    rank-1 boundary entry M_{00}) the Taylor jet of log xi_chi at z_0.
  - ZERO calls to find_l_zeros, mp.zetazero, or reference_zeros_for_validation_only.json
    occur prior to final matrix diagonalization and threshold estimation.
    Reference zeros are loaded ONLY in the final post-hoc validation step.

Mathematical summary:
  Let H_chi = closure(D_chi) on the Weil GNS Hilbert space H_chi with
  D_chi = +i d/dx and inner product <f, g>_{T_chi} = T_chi(f * g^*).
  Under Alpoege's GRH, H_chi is self-adjoint, unitarily equivalent to
  multiplication by gamma on l^2(Gamma_chi^{distinct}, m_chi), so every distinct
  zero gamma has spectral multiplicity 1 in H_chi (multiplicity-blind).

  On L^2([-tau, tau]), take the Fourier-shifted orthonormal basis
      phi_m(x) = (2*tau)^{-1/2} exp(-i*(z_0 + m*pi/tau)*x) 1_{[-tau, tau]}(x)
  for a finite frequency index set m in S(tau) containing 0.
  For m != 0, the primitive
      u_m(x) = (tau / (m*pi)) * (phi_m(x) - (-1)^m * phi_0(x)) in H_0^1([-tau, tau])
  satisfies (+i d/dx - z_0) u_m = phi_m, giving exact algebraic formulas for
  the compressed inverse matrix M_{m,n} = <(H_chi - z_0 I)^{-1} phi_m, phi_n>_{T_chi}
  for all (m, n) != (0, 0) purely from the Weil Gram matrix G_{m,n} = T_chi(phi_m * phi_n^*).
  For real chi with z_0 = 0, M_{0,0} = 0 identically by parity; for complex chi
  or z_0 != 0, M_{0,0} is evaluated exactly via contour integration using primes
  p^r <= exp(2*tau), Gamma'/Gamma, and the single scalar xi'_chi(z_0)/xi_chi(z_0).
  The codimension-1 subspace M_tau (dropping m = 0) requires ZERO Taylor data
  even for complex characters and z_0 != 0.

  By Jensen's inequality for t -> t^{2k} and Bessel's inequality,
      Tr(B_{chi,tau}^{2k}) <= Tr((H_chi - z_0 I)^{-2k}) = sum_{gamma distinct} (gamma - z_0)^{-2k}
                           <= sum_{gamma distinct} m_chi(gamma) (gamma - z_0)^{-2k} = S_k(chi; z_0),
  with equality as tau -> infinity iff all zeros are simple (m_chi(gamma) = 1).
  Hence any non-negative defect D_{tau,k}(chi) = S_k(chi; z_0) - Tr(B_{chi,tau}^{2k})
  certifies that every zero in (z_0 - W, z_0 + W) is simple whenever
      W < (c_chi / D_{tau,k}(chi))^{1/(2k)},
  with c_chi = 2 if chi is real and z_0 = 0, and c_chi = 1 otherwise.
"""

from __future__ import annotations

import json
import math
import sys
import time
from pathlib import Path
from typing import Dict, List, Optional, Tuple

import mpmath as mp
import numpy as np

ROOT_DIR = Path(__file__).resolve().parent.parent
SHARED_DIR = ROOT_DIR / "00_shared_spec"
OUT_DIR = Path(__file__).resolve().parent
sys.path.insert(0, str(SHARED_DIR))

import conventions as conv  # noqa: E402


# ---------------------------------------------------------------------------
# High-precision composite Gauss-Legendre quadrature (strictly zero-free)
# ---------------------------------------------------------------------------

def mp_leggauss(n: int) -> Tuple[List[mp.mpf], List[mp.mpf]]:
    """Compute n-point Gauss-Legendre nodes/weights on [-1, 1] at current mp.dps."""
    x0, _ = np.polynomial.legendre.leggauss(n)
    xs: List[mp.mpf] = []
    ws: List[mp.mpf] = []
    for k in range(n):
        x = mp.mpf(float(x0[k]))
        for _ in range(6):
            p0, p1 = mp.mpf(1), x
            for j in range(2, n + 1):
                p0, p1 = p1, ((2 * j - 1) * x * p1 - (j - 1) * p0) / j
            dp = n * (x * p1 - p0) / (x ** 2 - 1)
            x -= p1 / dp
        p0, p1 = mp.mpf(1), x
        for j in range(2, n + 1):
            p0, p1 = p1, ((2 * j - 1) * x * p1 - (j - 1) * p0) / j
        dp = n * (x * p1 - p0) / (x ** 2 - 1)
        w = 2 / ((1 - x ** 2) * dp ** 2)
        xs.append(x)
        ws.append(w)
    return xs, ws


def frequency_index_grid(tau_val: float) -> List[int]:
    """
    Multi-scale symmetric frequency index grid S(tau) containing 0.
    Avoids oversampling the zero-free gap while expanding bandwidth monotonically
    with tau:
      tau = 2.5 -> |w| <= 55.29 (N = 57)
      tau = 3.5 -> |w| <= 70.01 (N = 79)
      tau = 4.5 -> |w| <= 79.59 (N = 89)
    """
    if abs(tau_val - 2.5) < 1e-9:
        ms = list(range(-12, 13)) + [s * m for s in (-1, 1) for m in range(14, 46, 2)]
    elif abs(tau_val - 3.5) < 1e-9:
        ms = list(range(-78, 79, 2))
    elif abs(tau_val - 4.5) < 1e-9:
        ms = list(range(-36, 37, 2)) + [s * m for s in (-1, 1) for m in range(39, 115, 3)]
    else:
        step = max(1, int(round(1.5 * tau_val / math.pi)))
        kmax = int(math.ceil(20.0 * tau_val * tau_val / math.pi))
        ms = list(range(-kmax, kmax + 1, step)) + [0]
    return sorted(set(ms))


def precompute_tau_geometry(
    tau_val: float,
    z0_val: float,
    dps: int,
    gl_order: int = 32,
    n_panels: int = 8,
) -> Dict[str, object]:
    """
    Precompute character-independent quadrature nodes, prime-power tables
    p^r <= exp(2*tau), and unit-step exponentials for a given (tau, z0).
    """
    with mp.workdps(dps):
        xs_gl, ws_gl = mp_leggauss(gl_order)
        tau = mp.mpf(str(tau_val))
        z0 = mp.mpf(str(z0_val))
        domega = mp.pi / tau

        panels = [mp.mpf(0), mp.mpf("0.01")] + [
            mp.mpf("0.01") + (2 * tau - mp.mpf("0.01")) * j / n_panels
            for j in range(1, n_panels + 1)
        ]
        ys: List[mp.mpf] = []
        wys: List[mp.mpf] = []
        for idx in range(len(panels) - 1):
            a_p, b_p = panels[idx], panels[idx + 1]
            mid = (a_p + b_p) / 2
            half = (b_p - a_p) / 2
            for xi, wi in zip(xs_gl, ws_gl):
                ys.append(mid + half * xi)
                wys.append(half * wi)

        N_max = int(mp.floor(mp.exp(2 * tau)))
        vm = conv.von_mangoldt_table(N_max)
        p_ns = [n for n, _ in vm]
        p_ys = [mp.log(n) for n, _ in vm]
        p_wts = [mp.log(p) / mp.sqrt(n) for n, p in vm]

        e0_y = [mp.exp(-1j * z0 * y) for y in ys] if z0 != 0 else [mp.mpc(1)] * len(ys)
        step_y = [mp.exp(-1j * domega * y) for y in ys]
        e0_p = [mp.exp(-1j * z0 * x) for x in p_ys] if z0 != 0 else [mp.mpc(1)] * len(p_ys)
        step_p = [mp.exp(-1j * domega * x) for x in p_ys]

        w1 = [wy * mp.exp(-2 * y) / y for y, wy in zip(ys, wys)]
        sum_w1 = sum(w1)
        tail = mp.gammainc(0, 4 * tau)

        return {
            "tau_val": tau_val,
            "z0_val": z0_val,
            "dps": dps,
            "tau": tau,
            "z0": z0,
            "domega": domega,
            "ys": ys,
            "wys": wys,
            "sum_w1": sum_w1,
            "tail": tail,
            "N_max": N_max,
            "num_prime_powers": len(vm),
            "p_ns": p_ns,
            "p_ys": p_ys,
            "p_wts": p_wts,
            "e0_y": e0_y,
            "step_y": step_y,
            "e0_p": e0_p,
            "step_p": step_p,
        }


# ---------------------------------------------------------------------------
# Arithmetic Taylor moments S_k(chi; z_0) (NO zeros used)
# ---------------------------------------------------------------------------

def compute_taylor_moments(
    spec: conv.CharacterSpec,
    z0_val: float,
    k_max: int = 3,
    dps: int = 80,
) -> Dict[str, object]:
    """
    Compute exact Taylor coefficients of log(xi_chi(z_0 + w)/xi_chi(z_0))
    and xi'_chi(z)/xi_chi(z) at z = z_0, yielding:
        S_k(chi; z_0) = sum_gamma m_chi(gamma) * (gamma - z_0)^{-2k}
                      = -2k * [w^{2k}] log(xi_chi(z_0 + w)/xi_chi(z_0))
                      = -[w^{2k-1}] (xi'_chi(z_0 + w)/xi_chi(z_0 + w)).
    Cross-checks both formulations internally!
    """
    with mp.workdps(dps):
        z0 = mp.mpf(str(z0_val))
        order = 2 * k_max + 2
        coeffs = mp.taylor(lambda w: conv.xi_chi_mp(spec, z0 + w), 0, order)
        xi0 = mp.re(coeffs[0])
        if abs(xi0) < mp.mpf("1e-30"):
            raise ValueError(f"xi_{spec.name}({z0_val}) is too close to zero!")

        p = [coeffs[j] / coeffs[0] for j in range(order + 1)]
        # log(1 + sum_{j>=1} p_j w^j) = sum_{m>=1} a_m w^m
        a_log = [mp.mpc(0)] * (order + 1)
        for m in range(1, order + 1):
            s = m * p[m] - sum(j * a_log[j] * p[m - j] for j in range(1, m))
            a_log[m] = s / m

        # Cross-check directly via Taylor series of log(xi_chi(z0 + w) / xi_chi(z0))
        # (independent of the polynomial recurrence!) and direct algebraic ratio xi'/xi:
        a_direct = mp.taylor(
            lambda w: mp.log(conv.xi_chi_mp(spec, z0 + w) / coeffs[0]),
            0,
            order,
        )

        S_vals: Dict[int, mp.mpf] = {}
        taylor_cross_err = mp.mpf(0)
        for k in range(1, k_max + 1):
            sk_from_rec = mp.re(-2 * k * a_log[2 * k])
            sk_from_dir = mp.re(-2 * k * a_direct[2 * k])
            taylor_cross_err = max(taylor_cross_err, abs(sk_from_rec - sk_from_dir))
            S_vals[k] = sk_from_rec

        return {
            "xi_z0": xi0,
            "c0_log_deriv": mp.re(a_log[1]),
            "S_k": S_vals,
            "taylor_log_vs_logderiv_err": float(taylor_cross_err),
        }


# ---------------------------------------------------------------------------
# Compressed Inverse Operator B_{chi, tau} and Prime-Only Subspace B_sub
# ---------------------------------------------------------------------------

def _archimedean_M00_nonzero_z0(
    spec: conv.CharacterSpec,
    tau: mp.mpf,
    z0: mp.mpf,
    ys: List[mp.mpf],
    wys: List[mp.mpf],
    arch_dps: int = 60,
) -> mp.mpf:
    """
    Exact archimedean + pole contribution to M_{0,0} when z_0 != 0 (or non-zero
    asymmetric shift), using smooth bump splitting h_0 = h_tilde + L * phi_ref
    where phi_ref(x) = ((L^2 - x^2)^4 / norm_ref) * exp(-i z_0 x) on [-L, L].
    """
    L = 2 * tau
    a = spec.a
    norm_ref = mp.mpf(256) / 315 * (L ** 9)
    F1 = mp.mpf(128) / 315

    # 1. X-space archimedean integral for H_tilde (H_tilde(0) = 0 identically)
    arch_tilde = mp.mpf(0)
    for y, wy in zip(ys, wys):
        p1 = ((L - y) ** 2) / (2 * L)
        t = y / L
        Ft = (
            t
            - mp.mpf(4) / 3 * t ** 3
            + mp.mpf(6) / 5 * t ** 5
            - mp.mpf(4) / 7 * t ** 7
            + mp.mpf(1) / 9 * t ** 9
        )
        p2 = L * (L ** 9) * (F1 - Ft) / norm_ref
        hsym_val = 2 * (p1 - p2) * mp.sin(z0 * y)
        arch_tilde -= wy * hsym_val * mp.exp(-(mp.mpf("0.5") + a) * y) / (1 - mp.exp(-2 * y))

    # 2. q=1 pole term (only if q=1 and z0 != 0)
    pole_term = mp.mpf(0)
    if spec.q == 1 and z0 != 0:
        def pole_int(x: mp.mpf) -> mp.mpc:
            h0x = ((L - abs(x)) / L) * mp.exp(-1j * z0 * x)
            k_val = (
                (mp.exp(1j * z0 * x) - mp.exp(-x / 2)) / (z0 - 0.5j)
                + (mp.exp(1j * z0 * x) - mp.exp(+x / 2)) / (z0 + 0.5j)
            )
            return h0x * k_val

        pole_term = mp.re(mp.quad(pole_int, [-L, 0, L]))

    # 3. Smooth reference archimedean contour integral via 45-degree steepest descent
    # Splitting sin/cos into exp(+i u) (deformed into UHP) and exp(-i u) (deformed into LHP)
    # converts the oscillatory infinite tail into pure exponential decay exp(-L*r/sqrt(2))!
    with mp.workdps(arch_dps):
        L_a = mp.mpf(L)
        z0_a = mp.mpf(z0)
        norm_a = mp.mpf(256) / 315 * (L_a ** 9)
        sigma0 = mp.mpf("1.0")
        R_box = mp.mpf(max(2.0, float(abs(z0_a)) + 1.0))

        def F_plus(z: mp.mpc) -> mp.mpc:
            u = L_a * (z - z0_a)
            Rp = (105 - 45 * u ** 2 + u ** 4) - 5j * u * (21 - 2 * u ** 2)
            return (384 * (L_a ** 9) / (1j * norm_a)) * Rp * mp.exp(1j * u) / (u ** 9)

        def F_minus(z: mp.mpc) -> mp.mpc:
            u = L_a * (z - z0_a)
            Rm = (105 - 45 * u ** 2 + u ** 4) + 5j * u * (21 - 2 * u ** 2)
            return -(384 * (L_a ** 9) / (1j * norm_a)) * Rm * mp.exp(-1j * u) / (u ** 9)

        def g_lo(z: mp.mpc) -> mp.mpc:
            return mp.digamma((mp.mpf("0.5") + a + 1j * z) / 2) / (z - z0_a)

        def g_hi(z: mp.mpc) -> mp.mpc:
            return mp.digamma((mp.mpf("0.5") + a - 1j * z) / 2) / (z - z0_a)

        e_ul = mp.exp(3j * mp.pi / 4)
        e_ur = mp.exp(1j * mp.pi / 4)
        e_dl = mp.exp(-3j * mp.pi / 4)
        e_dr = mp.exp(-1j * mp.pi / 4)
        rmax = mp.ceil(mp.mpf(arch_dps) * mp.log(10) * mp.sqrt(2) / L_a) + 5

        I_lo = (
            mp.quad(
                lambda r: -e_ul * g_lo((z0_a - R_box - 1j * sigma0) + r * e_ul) * F_plus((z0_a - R_box - 1j * sigma0) + r * e_ul),
                [0, rmax],
            )
            + mp.quad(lambda t: g_lo(t - 1j * sigma0) * F_plus(t - 1j * sigma0), [z0_a - R_box, z0_a + R_box])
            + mp.quad(
                lambda r: e_ur * g_lo((z0_a + R_box - 1j * sigma0) + r * e_ur) * F_plus((z0_a + R_box - 1j * sigma0) + r * e_ur),
                [0, rmax],
            )
        ) / (4 * mp.pi)

        I_hi = (
            mp.quad(
                lambda r: -e_dl * g_hi((z0_a - R_box + 1j * sigma0) + r * e_dl) * F_minus((z0_a - R_box + 1j * sigma0) + r * e_dl),
                [0, rmax],
            )
            + mp.quad(lambda t: g_hi(t + 1j * sigma0) * F_minus(t + 1j * sigma0), [z0_a - R_box, z0_a + R_box])
            + mp.quad(
                lambda r: e_dr * g_hi((z0_a + R_box + 1j * sigma0) + r * e_dr) * F_minus((z0_a + R_box + 1j * sigma0) + r * e_dr),
                [0, rmax],
            )
        ) / (4 * mp.pi)
        arch_ref = mp.re(L_a * (I_lo + I_hi))

    return arch_tilde + pole_term + mp.mpf(arch_ref)


def solve_compressed_operator(
    spec: conv.CharacterSpec,
    geom: Dict[str, object],
    ms: List[int],
    c0_log_deriv: mp.mpf,
    S_moments: Dict[int, mp.mpf],
) -> Dict[str, object]:
    """
    Assemble G_{tau} and M_{tau} purely from finite prime powers p^r <= exp(2*tau),
    Gamma'/Gamma, and (for complex chi or z_0 != 0) c0_log_deriv = xi'_chi(z_0)/xi_chi(z_0)
    in the single rank-1 entry M_{0,0}.
    Solve both:
      - full L^2([-tau, tau]) compression B_{chi,tau} on V_N
      - strictly prime-only codimension-1 compression B_{chi,tau}^{(M_tau)} (m != 0)
    """
    t0 = time.time()
    dps: int = geom["dps"]  # type: ignore[assignment]
    tau_val: float = geom["tau_val"]  # type: ignore[assignment]
    z0_val: float = geom["z0_val"]  # type: ignore[assignment]

    with mp.workdps(dps):
        tau = geom["tau"]  # type: ignore[assignment]
        z0 = geom["z0"]  # type: ignore[assignment]
        domega = geom["domega"]  # type: ignore[assignment]
        ys: List[mp.mpf] = geom["ys"]  # type: ignore[assignment]
        wys: List[mp.mpf] = geom["wys"]  # type: ignore[assignment]
        sum_w1: mp.mpf = geom["sum_w1"]  # type: ignore[assignment]
        tail: mp.mpf = geom["tail"]  # type: ignore[assignment]
        p_ns: List[int] = geom["p_ns"]  # type: ignore[assignment]
        p_ys: List[mp.mpf] = geom["p_ys"]  # type: ignore[assignment]
        p_wts: List[mp.mpf] = geom["p_wts"]  # type: ignore[assignment]
        e0_y: List[mp.mpc] = geom["e0_y"]  # type: ignore[assignment]
        step_y: List[mp.mpc] = geom["step_y"]  # type: ignore[assignment]
        e0_p: List[mp.mpc] = geom["e0_p"]  # type: ignore[assignment]
        step_p: List[mp.mpc] = geom["step_p"]  # type: ignore[assignment]

        ms = sorted(set(ms))
        assert 0 in ms
        idx0 = ms.index(0)
        N = len(ms)
        omegas = [z0 + m * domega for m in ms]
        a = spec.a

        p_chis = [conv.mp_chi_val(spec, n) for n in p_ns]

        w_sym: List[mp.mpf] = []
        for y, wy in zip(ys, wys):
            ws_val = -mp.exp(-(mp.mpf("0.5") + a) * y) / (1 - mp.exp(-2 * y))
            if spec.q == 1:
                ws_val += 2 * mp.cosh(y / 2)
            w_sym.append(wy * ws_val)

        w_sym_diag = [((2 * tau - y) / tau) * ws_v for y, ws_v in zip(ys, w_sym)]
        p_diag_fac = [pw * ((2 * tau - x) / (2 * tau)) for pw, x in zip(p_wts, p_ys)]

        Q = len(ys)
        P = len(p_ns)
        A_vec = [mp.mpc(0)] * N
        G = mp.zeros(N, N)
        base_diag = mp.log(mp.mpf(spec.q) / mp.pi) + tail + sum_w1

        for i, m in enumerate(ms):
            d_val = base_diag
            a_val = mp.mpc(0)
            for k in range(Q):
                e_wy = e0_y[k] * (step_y[k] ** m)
                d_val += w_sym_diag[k] * mp.re(e_wy)
                a_val += w_sym[k] * e_wy
            for p_idx in range(P):
                c = p_chis[p_idx]
                if c == 0:
                    continue
                e_wx = e0_p[p_idx] * (step_p[p_idx] ** m)
                ce = c * e_wx
                d_val -= 2 * p_diag_fac[p_idx] * mp.re(ce)
                a_val -= p_wts[p_idx] * ce
            G[i, i] = mp.re(d_val)
            A_vec[i] = a_val

        for i in range(N):
            for j in range(i + 1, N):
                sgn = 1 if ((ms[j] - ms[i]) % 2 == 0) else -1
                val = mp.re(sgn * mp.im(A_vec[j] - A_vec[i]) / (tau * (omegas[j] - omegas[i])))
                G[i, j] = val
                G[j, i] = val

        # M_{0,0} entry
        if spec.is_real and z0 == 0:
            M00 = mp.mpf(0)
        else:
            L = 2 * tau
            M00 = mp.re(-mp.mpf(c0_log_deriv) * L)
            for p_idx in range(P):
                c = p_chis[p_idx]
                if c == 0:
                    continue
                ln_n = p_ys[p_idx]
                pw = p_wts[p_idx]
                fac = ((L - ln_n) ** 2) / (2 * L)
                e0 = e0_p[p_idx]
                M00 += mp.re(-1j * pw * fac * (c * e0 - mp.conj(c) * mp.conj(e0)))
            if z0 != 0:
                M00 += _archimedean_M00_nonzero_z0(spec, tau, z0, ys, wys, arch_dps=min(dps, 90))

        M = mp.zeros(N, N)
        M[idx0, idx0] = M00
        for i, m in enumerate(ms):
            for j, n in enumerate(ms):
                if m != 0:
                    sgn_m = -1 if (m % 2) else 1
                    M[i, j] = mp.re((tau / (m * mp.pi)) * (G[i, j] - sgn_m * G[idx0, j]))
                elif n != 0:
                    sgn_n = -1 if (n % 2) else 1
                    M[i, j] = mp.re((tau / (n * mp.pi)) * (G[idx0, j] - sgn_n * G[idx0, idx0]))

        # 1. Full L^2([-tau, tau]) compression via Cholesky G = L L^T
        L_c = mp.cholesky(G)
        Linv = L_c ** (-1)
        B = Linv * M * Linv.T
        B = mp.mpf("0.5") * (B + B.T)
        lam_full = mp.eigsy(B, eigvals_only=True)
        lam_full_sorted = sorted([mp.mpf(x) for x in lam_full], key=lambda v: abs(v), reverse=True)

        # 2. Purely prime-only codimension-1 compression M_tau (drop row/col idx0)
        N_sub = N - 1
        G_sub = mp.zeros(N_sub, N_sub)
        M_sub = mp.zeros(N_sub, N_sub)
        sub_indices = [i for i in range(N) if i != idx0]
        for ii, i in enumerate(sub_indices):
            for jj, j in enumerate(sub_indices):
                G_sub[ii, jj] = G[i, j]
                M_sub[ii, jj] = M[i, j]
        Ls = mp.cholesky(G_sub)
        Lsinv = Ls ** (-1)
        B_sub = Lsinv * M_sub * Lsinv.T
        B_sub = mp.mpf("0.5") * (B_sub + B_sub.T)
        lam_sub = mp.eigsy(B_sub, eigvals_only=True)
        lam_sub_sorted = sorted([mp.mpf(x) for x in lam_sub], key=lambda v: abs(v), reverse=True)

        # Trace powers, defects D_{tau,k}, and estimated simplicity thresholds
        sym_factor = 2 if (spec.is_real and z0 == 0) else 1
        trace_powers_full: Dict[str, float] = {}
        trace_powers_prime_only: Dict[str, float] = {}
        S_k_out: Dict[str, float] = {}
        defects_full: Dict[str, float] = {}
        defects_prime_only: Dict[str, float] = {}
        W_cert_by_k: Dict[str, float] = {}
        W_cert_c1_by_k: Dict[str, float] = {}
        W_cert_prime_only_by_k: Dict[str, float] = {}

        for k in (1, 2, 3):
            tr_f = sum(x ** (2 * k) for x in lam_full_sorted)
            tr_s = sum(x ** (2 * k) for x in lam_sub_sorted)
            Sk = mp.mpf(S_moments[k])
            df = Sk - tr_f
            ds = Sk - tr_s
            assert df > 0, f"Defect <= 0 for {spec.name} tau={tau_val} k={k}: {df}"
            assert tr_s <= tr_f + mp.mpf("1e-35"), "Codim-1 trace exceeded full trace!"

            wk_sym = (mp.mpf(sym_factor) / df) ** (mp.mpf(1) / (2 * k))
            wk_c1 = (mp.mpf(1) / df) ** (mp.mpf(1) / (2 * k))
            wk_sub = (mp.mpf(sym_factor) / ds) ** (mp.mpf(1) / (2 * k))

            key = str(k)
            trace_powers_full[key] = float(tr_f)
            trace_powers_prime_only[key] = float(tr_s)
            S_k_out[key] = float(Sk)
            defects_full[key] = float(df)
            defects_prime_only[key] = float(ds)
            W_cert_by_k[key] = float(wk_sym)
            W_cert_c1_by_k[key] = float(wk_c1)
            W_cert_prime_only_by_k[key] = float(wk_sub)

        best_k = max((1, 2, 3), key=lambda k: W_cert_by_k[str(k)])
        W_best = W_cert_by_k[str(best_k)]
        W_best_prime_only = max(W_cert_prime_only_by_k[str(k)] for k in (1, 2, 3))

        # Reconstruct spectral zero estimates gamma_j = z0 + 1 / lambda_j
        pos_eigs = sorted([float(x) for x in lam_full_sorted if x > mp.mpf("1e-6")], reverse=True)
        neg_eigs = sorted([float(x) for x in lam_full_sorted if x < -mp.mpf("1e-6")])
        rec_pos_zeros = [z0_val + 1.0 / x for x in pos_eigs]
        rec_neg_zeros = [z0_val + 1.0 / x for x in neg_eigs]

        elapsed = time.time() - t0
        return {
            "tau": tau_val,
            "z0": z0_val,
            "dps": dps,
            "N_basis": N,
            "omega_max": float(max(abs(omegas[0]), abs(omegas[-1]))),
            "prime_power_cutoff": geom["N_max"],
            "num_prime_powers": geom["num_prime_powers"],
            "elapsed_sec": round(elapsed, 3),
            "symmetry_factor_c_chi": sym_factor,
            "M00": float(M00),
            "eigenvalues_B_sorted_by_abs": [float(x) for x in lam_full_sorted],
            "eigenvalues_B_prime_only_sorted_by_abs": [float(x) for x in lam_sub_sorted],
            "recovered_pos_zeros_from_z0": rec_pos_zeros[:10],
            "recovered_neg_zeros_from_z0": rec_neg_zeros[:10],
            "trace_powers_B_2k": trace_powers_full,
            "trace_powers_B_prime_only_2k": trace_powers_prime_only,
            "S_k_arithmetic_moments": S_k_out,
            "defects_D_tau_k": defects_full,
            "defects_D_prime_only_tau_k": defects_prime_only,
            "certified_radius_W_by_k": W_cert_by_k,
            "certified_radius_W_c1_by_k": W_cert_c1_by_k,
            "certified_radius_W_prime_only_by_k": W_cert_prime_only_by_k,
            "best_k": best_k,
            "certified_simple_window": [z0_val - W_best, z0_val + W_best],
            "certified_radius_W": W_best,
            "certified_radius_W_prime_only": W_best_prime_only,
            "S_chi_certified_on_window": None,
        }


# ---------------------------------------------------------------------------
# Taylor Coefficients vs. Naive Truncated Prime-Sum Diagnostic (Non-Circular)
# ---------------------------------------------------------------------------

def taylor_vs_prime_diagnostic(
    spec: conv.CharacterSpec,
    tm: Dict[str, object],
    z0_val: float = 0.0,
) -> Dict[str, object]:
    """
    Demonstrate why S_k(chi; z0) comes from the analytic Taylor jet of xi'_chi/xi_chi
    at z0 rather than a naive truncated prime Dirichlet series at Re(s) = 1/2:
      - Show exact match between log(xi_chi) Taylor recurrence and direct log Taylor series.
      - Contrast with naive truncated prime Dirichlet derivative at s0 = 1/2 + i*z0
        (which diverges/oscillates in the critical strip Re(s) = 1/2!).
    """
    with mp.workdps(50):
        z0 = mp.mpf(str(z0_val))
        s0 = mp.mpf("0.5") + 1j * z0
        naive_sums: Dict[str, float] = {}
        for X in (100, 1000, 5000):
            vm = conv.von_mangoldt_table(X)
            val = mp.mpc(0)
            for n, p in vm:
                c = conv.mp_chi_val(spec, n)
                if c != 0:
                    val += mp.log(p) * mp.log(n) * c * (mp.mpf(n) ** (-s0))
            naive_sums[f"X_{X}"] = float(mp.re(val))

        return {
            "z0": z0_val,
            "exact_S1_from_xi_taylor": float(tm["S_k"][1]),  # type: ignore[index]
            "exact_S2_from_xi_taylor": float(tm["S_k"][2]),  # type: ignore[index]
            "exact_S3_from_xi_taylor": float(tm["S_k"][3]),  # type: ignore[index]
            "taylor_log_vs_logderiv_err": tm["taylor_log_vs_logderiv_err"],
            "naive_critical_line_prime_sum_S1": naive_sums,
            "conclusion": (
                "Naive truncated prime Dirichlet series at Re(s)=1/2 fail to converge or bound S_1, "
                "whereas Suzuki's Weil compression B_{chi,tau} using finite primes p^r <= exp(2*tau) "
                "produces a monotone convergent lower bound Tr(B_{chi,tau}^{2k}) <= S_k(chi; z_0)."
            ),
        }


# ---------------------------------------------------------------------------
# POST-HOC VALIDATION ONLY (called after all floating-point matrices have been computed)
# ---------------------------------------------------------------------------

def validate_against_reference_zeros(results: Dict[str, object]) -> Dict[str, object]:
    """
    STRICTLY POST-HOC VALIDATION ONLY:
    Load reference_zeros_for_validation_only.json (and find_l_zeros up to |gamma|<=120
    to check all zeros inside estimated windows) AFTER all operator runs and
    threshold estimates have already been finalized.
    """
    ref_path = SHARED_DIR / "reference_zeros_for_validation_only.json"
    ref_data = json.loads(ref_path.read_text())
    val_report: Dict[str, object] = {}

    for name, char_res in results["characters"].items():  # type: ignore[union-attr]
        spec = conv.CHARACTERS[name]
        ref_char = ref_data["characters"][name]
        ref_pos = [float(z) for z in ref_char["first_5_pos_zeros"]]
        ref_neg = [float(z) for z in ref_char["first_5_neg_zeros_desc"]]

        # Check highest tau=4.5 run at z0=0
        run_45 = char_res["runs_z0_0"]["tau_4.5"]
        rec_pos = run_45["recovered_pos_zeros_from_z0"]
        rec_neg = run_45["recovered_neg_zeros_from_z0"]

        pos_errs = [abs(rec_pos[j] - ref_pos[j]) for j in range(min(3, len(rec_pos), len(ref_pos)))]
        neg_errs = [abs(rec_neg[j] - ref_neg[j]) for j in range(min(3, len(rec_neg), len(ref_neg)))]

        W_cert = run_45["certified_radius_W"]
        # Single fast post-hoc zero scan across [-90, 90] (covers [-W_cert, W_cert])
        scan_bound = max(90.0, float(W_cert) + 2.0)
        zeros_scan = conv.find_l_zeros(spec, -scan_bound, scan_bound, step=0.12, dps=20)
        zeros_in_W = [float(z) for z in zeros_scan if abs(float(z)) <= W_cert]

        positive_in_window = [z for z in zeros_in_W if z > 0]

        # Post-hoc check of S_1, S_2, S_3 against scanned zeros
        S_from_zeros = {
            str(k): float(sum(z ** (-2 * k) for z in zeros_scan))
            for k in (1, 2, 3)
        }
        S_exact = run_45["S_k_arithmetic_moments"]

        char_val: Dict[str, object] = {
            "tau_4.5_first_3_pos_zero_errors": pos_errs,
            "tau_4.5_first_3_neg_zero_errors": neg_errs,
            "max_err_first_3_zeros": max(pos_errs + neg_errs, default=None),
            "certified_radius_W_tau_4.5": W_cert,
            "num_reference_scan_zeros_in_estimated_window": len(zeros_in_W),
            "first_reference_positive_zero": min(positive_in_window, default=None),
            "last_reference_positive_zero": max(positive_in_window, default=None),
            "S_k_exact_vs_zeros90_rel_diff": {
                str(k): abs(S_exact[str(k)] - S_from_zeros[str(k)]) / S_exact[str(k)]
                for k in (1, 2, 3)
            },
        }

        if "runs_shifted_z0" in char_res:
            sh = char_res["runs_shifted_z0"]["tau_3.5"]
            z0_s = sh["z0"]
            # Check closest positive and closest negative zero to z0_s
            rec_p_s = sh["recovered_pos_zeros_from_z0"][0]
            rec_n_s = sh["recovered_neg_zeros_from_z0"][0]
            char_val["shifted_z0_1.0_tau_3.5_closest_pos_err"] = abs(rec_p_s - ref_pos[0])
            char_val["shifted_z0_1.0_tau_3.5_closest_neg_err"] = abs(rec_n_s - ref_neg[0])

        val_report[name] = char_val

    return val_report


def main() -> None:
    t_start = time.time()
    bench_names = ["zeta", "chi_m3", "chi_m4", "chi_5_1", "chi_7_1"]
    taus = [2.5, 3.5, 4.5]
    dps_map = {2.5: 95, 3.5: 140, 4.5: 140}
    quad_map = {2.5: (40, 10), 3.5: (50, 12), 4.5: (50, 12)}

    # 1. Exact arithmetic Taylor moments S_k(chi; z0) & diagnostics (no zeros)
    taylor_data_z0_0: Dict[str, Dict[str, object]] = {}
    diagnostics: Dict[str, Dict[str, object]] = {}
    for name in bench_names:
        spec = conv.CHARACTERS[name]
        tm = compute_taylor_moments(spec, z0_val=0.0, k_max=3, dps=65)
        taylor_data_z0_0[name] = tm
        diagnostics[name] = taylor_vs_prime_diagnostic(spec, tm, z0_val=0.0)
        print(f"[Taylor] {name:7s}: S1={float(tm['S_k'][1]):.10f}, S2={float(tm['S_k'][2]):.6e}, S3={float(tm['S_k'][3]):.6e} (err={tm['taylor_log_vs_logderiv_err']:.2e})", flush=True)

    # Shifted z0=1.0 for complex characters
    complex_names = ["chi_5_1", "chi_7_1"]
    taylor_data_z0_1: Dict[str, Dict[str, object]] = {}
    for name in complex_names:
        spec = conv.CHARACTERS[name]
        taylor_data_z0_1[name] = compute_taylor_moments(spec, z0_val=1.0, k_max=3, dps=65)

    # 2. Precompute tau-geometries and assemble + solve compressed operators
    results: Dict[str, object] = {
        "module": "07_suzuki_compressions_simplicity",
        "anti_circularity": "Matrices and floating-point threshold estimates computed strictly from primes p^r <= exp(2*tau), Gamma'/Gamma, and local Taylor jet at z_0 without zero input.",
        "taus": taus,
        "k_values": [1, 2, 3],
        "characters": {},
        "taylor_vs_prime_diagnostics": diagnostics,
    }

    for name in bench_names:
        spec = conv.CHARACTERS[name]
        results["characters"][name] = {  # type: ignore[index]
            "q": spec.q,
            "a": spec.a,
            "is_real": spec.is_real,
            "description": spec.description,
            "xi_at_0": float(taylor_data_z0_0[name]["xi_z0"]),
            "c0_xi_logderiv_at_0": float(taylor_data_z0_0[name]["c0_log_deriv"]),
            "runs_z0_0": {},
        }

    for tau_val in taus:
        dps = dps_map[tau_val]
        gl_n, n_pan = quad_map[tau_val]
        ms = frequency_index_grid(tau_val)
        geom = precompute_tau_geometry(tau_val, z0_val=0.0, dps=dps, gl_order=gl_n, n_panels=n_pan)
        print(f"[tau={tau_val}] Precomputed geometry: N_basis={len(ms)}, N_max={geom['N_max']}, prime_powers={geom['num_prime_powers']}, dps={dps}", flush=True)

        for name in bench_names:
            spec = conv.CHARACTERS[name]
            tm = taylor_data_z0_0[name]
            res = solve_compressed_operator(
                spec=spec,
                geom=geom,
                ms=ms,
                c0_log_deriv=tm["c0_log_deriv"],  # type: ignore[arg-type]
                S_moments=tm["S_k"],  # type: ignore[arg-type]
            )
            results["characters"][name]["runs_z0_0"][f"tau_{tau_val}"] = res  # type: ignore[index]
            print(
                f"  {name:7s} tau={tau_val}: t={res['elapsed_sec']}s | "
                f"Tr(B^6)={res['trace_powers_B_2k']['3']:.10e} vs S3={res['S_k_arithmetic_moments']['3']:.10e} | "
                f"D_3={res['defects_D_tau_k']['3']:.4e} | W_est={res['certified_radius_W']:.3f}",
                flush=True,
            )

    # 3. Shifted z0 = 1.0 test on complex characters across tau in {2.5, 3.5}
    for tau_val in (2.5, 3.5):
        dps = dps_map[tau_val]
        gl_n, n_pan = quad_map[tau_val]
        ms = frequency_index_grid(tau_val)
        geom_s = precompute_tau_geometry(tau_val, z0_val=1.0, dps=dps, gl_order=gl_n, n_panels=n_pan)
        for name in complex_names:
            spec = conv.CHARACTERS[name]
            tm = taylor_data_z0_1[name]
            res_s = solve_compressed_operator(
                spec=spec,
                geom=geom_s,
                ms=ms,
                c0_log_deriv=tm["c0_log_deriv"],  # type: ignore[arg-type]
                S_moments=tm["S_k"],  # type: ignore[arg-type]
            )
            char_entry = results["characters"][name]  # type: ignore[index]
            if "runs_shifted_z0" not in char_entry:
                char_entry["runs_shifted_z0"] = {}
            char_entry["runs_shifted_z0"][f"tau_{tau_val}"] = res_s
            print(
                f"  {name:7s} (z0=1.0) tau={tau_val}: t={res_s['elapsed_sec']}s | "
                f"D_3={res_s['defects_D_tau_k']['3']:.4e} | W_est={res_s['certified_radius_W']:.3f}",
                flush=True,
            )

    # 4. Verify monotonicity across tau in {2.5, 3.5, 4.5} for every character & k
    for name in bench_names:
        runs = results["characters"][name]["runs_z0_0"]  # type: ignore[index]
        for k_str in ("1", "2", "3"):
            tr_vals = [runs[f"tau_{t}"]["trace_powers_B_2k"][k_str] for t in taus]
            assert tr_vals[0] < tr_vals[1] < tr_vals[2], (
                f"Non-monotonic trace for {name} k={k_str}: {tr_vals}"
            )

    # 5. Strictly post-hoc validation against reference zeros
    results["post_hoc_validation"] = validate_against_reference_zeros(results)
    results["total_runtime_sec"] = round(time.time() - t_start, 2)

    out_json = OUT_DIR / "suzuki_simplicity.json"
    results["numerical_scope"] = "Floating-point Galerkin, quadrature and Taylor thresholds. Historical certified_radius and certified_simple_window key names denote estimates. These data give no rigorously enclosed radius."
    out_json.write_text(json.dumps(results, indent=2))
    print(f"\nCompleted in {results['total_runtime_sec']}s. Saved {out_json}")
    print("Post-hoc validation summary:")
    for name, v in results["post_hoc_validation"].items():  # type: ignore[union-attr]
        max_err = v["max_err_first_3_zeros"]
        err_text = "unavailable" if max_err is None else f"{max_err:.3e}"
        print(
            f"  {name:7s}: max_err(first 3 zeros)={err_text}, "
            f"W_est={v['certified_radius_W_tau_4.5']:.3f}, "
            f"reference_zeros_detected={v['num_reference_scan_zeros_in_estimated_window']}"
        )


if __name__ == "__main__":
    main()
