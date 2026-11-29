"""
Module 10: Berry-Keating Semiclassical Weyl Law, Zeta-Regularized Spectral
Determinants, and GUE Nearest-Neighbor Spacing Statistics.

Computes and verifies for the Hilbert-Polya operator H_chi:
1. Semiclassical Weyl counting law N_+(H_chi, T) and N_-(H_chi, T) vs the
   Riemann-von Mangoldt asymptotic (and exact argument-principle remainder
   S_chi^+(T), S_chi^-(T), plus N_+ - N_- asymmetry) up to T = 100 for
   zeta, chi_m4, chi_5_1, and chi_7_1.
2. 40+ digit verification of the zeta-regularized spectral determinant
   det_zeta((z - H_chi)_reg) = exp(B_chi * z) * prod_gamma (1 - z/gamma)*exp(z/gamma)
   = xi_chi(z) / xi_chi(0) for zeta, chi_m4, and chi_5_1 across complex test
   points z (plus Deninger's spectral-zeta representation and exact verification
   of B_chi = xi'_chi(0)/xi_chi(0) = -Im(L'(1/2, chi)/L(1/2, chi))).
3. Unfolded GUE nearest-neighbor eigenvalue spacing statistics for the first
   200 positive zeros of zeta and chi_5_1 (plus negative branch of chi_5_1)
   compared against Wigner surmise GUE, GOE, and Poisson distributions.
"""

from __future__ import annotations

import json
import math
import sys
import time
from pathlib import Path
from typing import Dict, List, Sequence, Tuple

import mpmath as mp
import numpy as np
from scipy import stats

SHARED_DIR = Path(__file__).resolve().parent.parent / "00_shared_spec"
sys.path.insert(0, str(SHARED_DIR))
import conventions as conv  # noqa: E402


OUT_DIR = Path(__file__).resolve().parent


# ---------------------------------------------------------------------------
# Fast two-stage root finding + exact argument-principle certification
# ---------------------------------------------------------------------------

def _unwrapped_arg_along_points(vals: Sequence[mp.mpc]) -> Tuple[mp.mpf, mp.mpf]:
    """Return (initial_arg, total_delta_arg) along a sequence of nonzero complex values."""
    a0 = mp.arg(vals[0])
    total_delta = mp.mpf(0)
    for v_prev, v_cur in zip(vals[:-1], vals[1:]):
        total_delta += mp.arg(v_cur / v_prev)
    return a0, total_delta


def _adaptive_arg_delta_L(
    spec: conv.CharacterSpec,
    s_start: mp.mpc,
    s_end: mp.mpc,
    n_init: int = 40,
    max_step_angle: float = 0.45,
) -> mp.mpf:
    """
    Compute continuous Delta arg L(s, chi) along the straight line segment
    [s_start, s_end] (assumed zero-free and pole-free), adaptively bisecting
    any sub-interval where the phase jump exceeds max_step_angle.
    """
    pts = [s_start + (s_end - s_start) * mp.mpf(k) / n_init for k in range(n_init + 1)]
    vals = [conv.dirichlet_L_mp(spec, p) for p in pts]

    def seg_delta(sa: mp.mpc, sb: mp.mpc, va: mp.mpc, vb: mp.mpc, depth: int = 0) -> mp.mpf:
        d = mp.arg(vb / va)
        if abs(d) > max_step_angle and depth < 12:
            sm = (sa + sb) / 2
            vm = conv.dirichlet_L_mp(spec, sm)
            return seg_delta(sa, sm, va, vm, depth + 1) + seg_delta(sm, sb, vm, vb, depth + 1)
        return d

    total = mp.mpf(0)
    for k in range(n_init):
        total += seg_delta(pts[k], pts[k + 1], vals[k], vals[k + 1])
    return total


def compute_weyl_branch_constants(spec: conv.CharacterSpec, dps: int = 55) -> Dict[str, mp.mpf]:
    """
    Compute exact constants c_+(chi), c_-(chi) in:
      N_pm(H_chi, T) = (T / 2pi) * log(q*T / (2pi*e)) + c_pm(chi) + S_chi^pm(T) + O(1/T).
    Here:
      c_arch = 7/8 for q=1; (2*a - 1)/8 for q>1.
      delta_half_to_2 = Delta_{[1/2, 2]} arg L(sigma, chi) (vanishes for real chi).
      c_plus = c_arch + delta_half_to_2 / pi,
      c_minus = c_arch - delta_half_to_2 / pi.
    """
    with mp.workdps(dps):
        if spec.q == 1:
            delta_half_to_2 = mp.mpf(0)
            c_arch = mp.mpf(7) / 8
        else:
            # Split [1/2, 2] around 1.0 to avoid hitting Hurwitz zeta(1, r/q) directly.
            d1 = _adaptive_arg_delta_L(spec, mp.mpc("0.5", 0), mp.mpc("0.95", 0), n_init=12)
            d2 = _adaptive_arg_delta_L(spec, mp.mpc("0.95", 0), mp.mpc("1.05", 0), n_init=4)
            # Avoid exact sigma=1 inside n_init=4 by using odd n_init=3:
            d2 = _adaptive_arg_delta_L(spec, mp.mpc("0.95", 0), mp.mpc("1.05", 0), n_init=3)
            d3 = _adaptive_arg_delta_L(spec, mp.mpc("1.05", 0), mp.mpc("2.0", 0), n_init=16)
            delta_half_to_2 = d1 + d2 + d3
            c_arch = mp.mpf(2 * spec.a - 1) / 8
        c_plus = c_arch + delta_half_to_2 / mp.pi
        c_minus = c_arch - delta_half_to_2 / mp.pi
        return {
            "c_arch": c_arch,
            "delta_half_to_2_over_pi": delta_half_to_2 / mp.pi,
            "c_plus": c_plus,
            "c_minus": c_minus,
        }


def exact_weyl_and_S(
    spec: conv.CharacterSpec,
    T: float,
    branch_consts: Dict[str, mp.mpf],
    dps: int = 35,
) -> Dict[str, mp.mpf]:
    """
    Compute exact argument-principle zero count N_+^{exact}(T), N_-^{exact}(T),
    smooth Weyl predictions, and exact S_chi^+(T), S_chi^-(T) via contour
    1/2 -> 2 -> 2 +- iT -> 1/2 +- iT.
    """
    with mp.workdps(dps):
        Tm = mp.mpf(T)
        if spec.q == 1:
            # For zeta, factor 0.5*s*(s-1) adds +pi along 2 -> 2+iT -> 1/2+iT
            arch_exact = (-Tm / 2 * mp.log(mp.pi) + mp.im(mp.loggamma(mp.mpc("0.25", Tm / 2))) + mp.pi) / mp.pi
            # Along 2 -> 2+iT -> 1/2+iT, Delta arg((s-1)) + Delta arg(zeta) stays regular;
            # specifically Delta arg(zeta) on 2 -> 2+iT -> 1/2+iT is pi * S(T).
            n_v = max(60, int(4 * T))
            dv = _adaptive_arg_delta_L(spec, mp.mpc(2, 0), mp.mpc(2, Tm), n_init=n_v)
            dh = _adaptive_arg_delta_L(spec, mp.mpc(2, Tm), mp.mpc("0.5", Tm), n_init=30)
            Sp = (dv + dh) / mp.pi
            Sm = Sp
        else:
            arch_exact = (Tm / 2 * mp.log(mp.mpf(spec.q) / mp.pi) + mp.im(mp.loggamma(mp.mpc((0.5 + spec.a) / 2, Tm / 2)))) / mp.pi
            n_v = max(60, int(4 * T))
            dv_p = _adaptive_arg_delta_L(spec, mp.mpc(2, 0), mp.mpc(2, Tm), n_init=n_v)
            dh_p = _adaptive_arg_delta_L(spec, mp.mpc(2, Tm), mp.mpc("0.5", Tm), n_init=30)
            Sp = (dv_p + dh_p) / mp.pi
            if spec.is_real:
                Sm = Sp
            else:
                dv_m = _adaptive_arg_delta_L(spec, mp.mpc(2, 0), mp.mpc(2, -Tm), n_init=n_v)
                dh_m = _adaptive_arg_delta_L(spec, mp.mpc(2, -Tm), mp.mpc("0.5", -Tm), n_init=30)
                Sm = -(dv_m + dh_m) / mp.pi

        d_line = branch_consts["delta_half_to_2_over_pi"]
        N_plus_exact = arch_exact + d_line + Sp
        N_minus_exact = arch_exact - d_line + Sm

        weyl_main = (Tm / (2 * mp.pi)) * mp.log(mp.mpf(spec.q) * Tm / (2 * mp.pi * mp.e))
        N_plus_smooth = weyl_main + branch_consts["c_plus"]
        N_minus_smooth = weyl_main + branch_consts["c_minus"]

        return {
            "N_plus_exact": N_plus_exact,
            "N_minus_exact": N_minus_exact,
            "N_plus_smooth": N_plus_smooth,
            "N_minus_smooth": N_minus_smooth,
            "arch_exact": arch_exact,
            "S_plus": Sp,
            "S_minus": Sm,
        }


def _Z_real_fp(spec: conv.CharacterSpec, t: float, u_arg: float) -> float:
    """Fast hardware float64 rotated Z_chi(t) with same zeros and signs as xi_chi(t)."""
    s = 0.5 + 1j * t
    if spec.q == 1:
        theta = -0.5 * t * math.log(math.pi) + float(mp.fp.loggamma(0.25 + 0.5j * t).imag)
        zval = mp.fp.zeta(s)
        return -(math.cos(theta) * zval.real - math.sin(theta) * zval.imag)
    q = spec.q
    Lval = 0j
    for r in range(1, q):
        c = spec.values[r]
        if c != 0:
            Lval += c * mp.fp.zeta(s, r / q)
    Lval *= q ** (-s)
    theta = u_arg + 0.5 * t * math.log(q / math.pi) + float(mp.fp.loggamma((0.5 + spec.a) / 2.0 + 0.5j * t).imag)
    return math.cos(theta) * Lval.real - math.sin(theta) * Lval.imag


def _Z_real_mp(spec: conv.CharacterSpec, t: mp.mpf, u_arg: mp.mpf) -> mp.mpf:
    """Arbitrary-precision rotated Z_chi(t) with same zeros and signs as xi_chi(t)."""
    t_m = mp.mpf(t)
    s = mp.mpc("0.5", t_m)
    if spec.q == 1:
        theta = -(t_m / 2) * mp.log(mp.pi) + mp.im(mp.loggamma(mp.mpc("0.25", t_m / 2)))
        return -mp.re(mp.exp(1j * theta) * mp.zeta(s))
    theta = u_arg + (t_m / 2) * mp.log(mp.mpf(spec.q) / mp.pi) + mp.im(mp.loggamma(mp.mpc((0.5 + spec.a) / 2, t_m / 2)))
    return mp.re(mp.exp(1j * theta) * conv.dirichlet_L_mp(spec, s))


def find_zeros_certified(
    spec: conv.CharacterSpec,
    t_min: float,
    t_max: float,
    step: float = 0.08,
    target_dps: int = 25,
) -> Tuple[List[mp.mpf], List[mp.mpf]]:
    """
    Fast two-stage root finder:
    1. Hardware float64 scan of Z_chi(t) over [0, max(|t_min|, |t_max|)] (exploiting
       symmetry for real characters).
    2. Progressive secant/Anderson refinement in mpmath up to target_dps.
    Returns (pos_zeros, neg_zeros) sorted ascending (pos) and descending (neg).
    """
    with mp.workdps(30):
        u_arg_hp = mp.arg(conv._eps_inv_sqrt_mp(spec))
        u_arg_f = float(u_arg_hp)

    def scan_brackets(a_lo: float, b_hi: float, h: float) -> List[Tuple[float, float]]:
        n_pts = int(math.ceil((b_hi - a_lo) / h))
        xs = [a_lo + k * (b_hi - a_lo) / n_pts for k in range(n_pts + 1)]
        vals = [_Z_real_fp(spec, x, u_arg_f) for x in xs]
        br = []
        for k in range(len(xs) - 1):
            if vals[k] * vals[k + 1] <= 0:
                br.append((xs[k], xs[k + 1]))
        return br

    def refine_brackets(brackets: Sequence[Tuple[float, float]]) -> List[mp.mpf]:
        roots: List[mp.mpf] = []
        # Stage 1: Anderson at dps=22
        stage1: List[mp.mpf] = []
        with mp.workdps(22):
            u_a = mp.arg(conv._eps_inv_sqrt_mp(spec))
            for a, b in brackets:
                r = mp.findroot(lambda t: _Z_real_mp(spec, t, u_a), (mp.mpf(a), mp.mpf(b)), solver="anderson", tol=mp.mpf("1e-17"))
                stage1.append(mp.re(r))
        if target_dps <= 20:
            return stage1
        # Stage 2: fast secant up to target_dps + 15
        stages = []
        if target_dps > 55:
            stages.append((60, "1e-16", "1e-50"))
            stages.append((target_dps + 15, "1e-48", f"1e-{target_dps + 2}"))
        else:
            stages.append((target_dps + 15, "1e-16", f"1e-{target_dps + 2}"))

        cur = stage1
        for wdps, delta_str, tol_str in stages:
            nxt: List[mp.mpf] = []
            with mp.workdps(wdps):
                u_a = mp.arg(conv._eps_inv_sqrt_mp(spec))
                d = mp.mpf(delta_str)
                tol_m = mp.mpf(tol_str)
                for r in cur:
                    r_ref = mp.findroot(lambda t: _Z_real_mp(spec, t, u_a), (r - d, r + d), solver="secant", tol=tol_m)
                    nxt.append(mp.re(r_ref))
            cur = nxt
        with mp.workdps(target_dps + 15):
            for r in cur:
                if not roots or abs(r - roots[-1]) > mp.mpf("1e-7"):
                    roots.append(r)
        return roots

    if spec.is_real:
        T_hi = max(abs(t_min), abs(t_max))
        br_pos = scan_brackets(0.0, T_hi, step)
        pos_all = [r for r in refine_brackets(br_pos) if r > 0]
        with mp.workdps(target_dps + 15):
            pos_zeros = [r for r in pos_all if t_min <= float(r) <= t_max]
            neg_zeros = [-r for r in pos_all if t_min <= -float(r) <= t_max]
            neg_zeros.sort(reverse=True)
        return pos_zeros, neg_zeros

    br_pos = scan_brackets(0.0, max(0.0, t_max), step) if t_max > 0 else []
    br_neg = scan_brackets(min(0.0, t_min), 0.0, step) if t_min < 0 else []
    pos_zeros = [r for r in refine_brackets(br_pos) if r > 0]
    neg_zeros = [r for r in refine_brackets(br_neg) if r < 0]
    neg_zeros.sort(reverse=True)
    return pos_zeros, neg_zeros


# ---------------------------------------------------------------------------
# Zeta-regularized spectral determinant & Cauchy-circle Hadamard verification
# ---------------------------------------------------------------------------

def verify_spectral_determinant_40d(
    spec: conv.CharacterSpec,
    T_zeros: float = 100.0,
    K_tail: int = 56,
    work_dps: int = 145,
) -> Dict[str, object]:
    """
    Verify at >40 digits that:
      det_zeta((z - H_chi)_reg) = exp(B_chi * z) * prod_gamma (1 - z/gamma)*exp(z/gamma)
                                = xi_chi(z) / xi_chi(0).
    Uses:
    1. All exact eigenvalues |gamma| <= T_zeros refined to >120 digits.
    2. Spectral moments sigma_k = sum_gamma gamma^{-k} (2 <= k <= K_tail) via
       Cauchy's integral formula on |z| = r_circle inside the zero-free disk
       around z=0, giving the tail sum_{|\gamma| > T_zeros} (log(1-z/\gamma) + z/\gamma)
       to >45 digits even at complex test points z with |z| > |gamma_1|.
    3. Raw truncated Hadamard convergence vs T (with and without B_chi).
    4. Independent Deninger spectral-zeta verification at Im(z) = 16 using
       only prime powers <= 1200 + Hurwitz zeta.
    """
    pos_z, neg_z = find_zeros_certified(spec, -T_zeros, T_zeros, step=0.07, target_dps=work_dps - 15)
    all_zeros = sorted(pos_z + neg_z)

    # Check exact count against Argument Principle at T_zeros
    bconsts = compute_weyl_branch_constants(spec, dps=55)
    ap_chk = exact_weyl_and_S(spec, T_zeros, bconsts, dps=35)
    expected_pos = int(round(float(ap_chk["N_plus_exact"])))
    expected_neg = int(round(float(ap_chk["N_minus_exact"])))
    if len(pos_z) != expected_pos or len(neg_z) != expected_neg:
        raise RuntimeError(
            f"Zero count mismatch for {spec.name} at T={T_zeros}: "
            f"pos={len(pos_z)} vs {expected_pos}, neg={len(neg_z)} vs {expected_neg}"
        )

    test_points = [
        ("z_inside_1", mp.mpc("1.2", "0.7")),
        ("z_inside_2", mp.mpc("-2.3", "1.5")),
        ("z_outside_1", mp.mpc("7.5", "1.8")),
        ("z_outside_2", mp.mpc("15.0", "-2.0")),
    ]

    with mp.workdps(work_dps):
        u = conv._eps_inv_sqrt_mp(spec)
        xi0 = u * conv.completed_Lambda_mp(spec, mp.mpf("0.5"))

        # Check B_chi directly via central difference / mp.diff and -Im(L'(1/2)/L(1/2))
        xi_p0 = mp.diff(lambda z: u * conv.completed_Lambda_mp(spec, mp.mpf("0.5") + 1j * z), mp.mpf(0))
        B_direct = xi_p0 / xi0
        if spec.q > 1:
            L_half = conv.dirichlet_L_mp(spec, mp.mpf("0.5"))
            Lp_half = mp.diff(lambda s: conv.dirichlet_L_mp(spec, s), mp.mpf("0.5"))
            B_from_L = -mp.im(Lp_half / L_half)
            B_L_diff = abs(B_direct - B_from_L)
        else:
            B_from_L = mp.mpf(0)
            B_L_diff = abs(B_direct)

        # Cauchy circle around z=0 for log(xi_chi(z)/xi_chi(0)) = B_chi*z - sum_{k>=2} (sigma_k/k)*z^k
        gamma_min = min(abs(g) for g in all_zeros)
        r_circle = mp.mpf("2.0") if float(gamma_min) < 5.0 else mp.mpf("2.8")
        M_pts = 260
        f_vals = [mp.mpc(0)] * M_pts
        for j in range(M_pts // 2 + 1):
            theta = 2 * mp.pi * j / M_pts
            zc = r_circle * mp.exp(1j * theta)
            val = mp.log((u * conv.completed_Lambda_mp(spec, mp.mpf("0.5") + 1j * zc)) / xi0)
            f_vals[j] = val
            if 0 < j < M_pts - j:
                f_vals[M_pts - j] = mp.conj(val)

        coeffs: List[mp.mpf] = []
        for k in range(K_tail + 1):
            ck = sum(f_vals[j] * mp.exp(-2j * mp.pi * j * k / M_pts) for j in range(M_pts)) / (M_pts * (r_circle ** k))
            coeffs.append(mp.re(ck))

        B_cauchy = coeffs[1]
        sigmas = {k: -k * coeffs[k] for k in range(2, K_tail + 1)}
        sigma_tails = {k: sigmas[k] - sum(g ** (-k) for g in all_zeros) for k in range(2, K_tail + 1)}

        point_results = []
        for label, z_pt in test_points:
            rhs = (u * conv.completed_Lambda_mp(spec, mp.mpf("0.5") + 1j * z_pt)) / xi0
            # Explicit finite Hadamard product over all eigenvalues |gamma| <= T_zeros
            prod_fin = mp.exp(B_direct * z_pt)
            prod_no_B = mp.mpc(1)
            for g in all_zeros:
                fac = (1 - z_pt / g) * mp.exp(z_pt / g)
                prod_fin *= fac
                prod_no_B *= fac

            tail_log = -sum((z_pt ** k / k) * sigma_tails[k] for k in range(2, K_tail + 1))
            det_full = prod_fin * mp.exp(tail_log)

            abs_err = abs(det_full - rhs)
            rel_err = abs_err / abs(rhs)
            raw_rel_err = abs(prod_fin - rhs) / abs(rhs)
            no_B_rel_err = abs(prod_no_B - rhs) / abs(rhs)

            point_results.append({
                "label": label,
                "z": [float(mp.re(z_pt)), float(mp.im(z_pt))],
                "xi_ratio_real": mp.nstr(mp.re(rhs), 45),
                "xi_ratio_imag": mp.nstr(mp.im(rhs), 45),
                "det_zeta_real": mp.nstr(mp.re(det_full), 45),
                "det_zeta_imag": mp.nstr(mp.im(det_full), 45),
                "abs_err": float(abs_err),
                "rel_err": float(rel_err),
                "raw_truncated_rel_err": float(raw_rel_err),
                "no_B_chi_truncated_rel_err": float(no_B_rel_err),
                "digits_verified": round(-float(mp.log10(rel_err)), 2) if rel_err > 0 else 100.0,
            })

        # Raw truncation convergence across T_cut = 30, 60, 100 at z = 1.2 + 0.7i
        z_conv = mp.mpc("1.2", "0.7")
        rhs_conv = (u * conv.completed_Lambda_mp(spec, mp.mpf("0.5") + 1j * z_conv)) / xi0
        trunc_conv = []
        for T_cut in [30.0, 60.0, 100.0]:
            sub_z = [g for g in all_zeros if abs(g) <= T_cut]
            p_sub = mp.exp(B_direct * z_conv)
            for g in sub_z:
                p_sub *= (1 - z_conv / g) * mp.exp(z_conv / g)
            trunc_conv.append({
                "T_cut": T_cut,
                "num_eigenvalues": len(sub_z),
                "raw_rel_err": float(abs(p_sub - rhs_conv) / abs(rhs_conv)),
            })

    # Deninger spectral-zeta check at z_D = 2.0 + 16.0j using prime powers <= 1500
    with mp.workdps(65):
        u = conv._eps_inv_sqrt_mp(spec)
        z_D = mp.mpc("2.0", "16.0")
        z_D0 = mp.mpc("0.0", "16.0")
        # Compare difference -zeta'_+(0, z_D) - (-zeta'_+(0, z_D0)) - i*(z_D - z_D0)/2 * log(q/(2*pi))
        # against log(xi_chi(z_D) / xi_chi(z_D0)) purely from Lerch/loggamma + prime powers <= 1500!
        vm = conv.von_mangoldt_table(1500)
        prime_logs: Dict[int, mp.mpf] = {}

        def deninger_log_det_prime_only(z_val: mp.mpc) -> mp.mpc:
            # Computes -zeta'_+(0, z_val) - i*z_val/2 * log(q/(2*pi)) up to z-independent constant
            # Using Lerch's exact identity: zeta'(0, w) = loggamma(w) - 0.5*log(2*pi)
            w = (mp.mpf("0.5") + spec.a - 1j * z_val) / 2
            arch = -mp.log(2) * (mp.mpf("0.5") - w) + mp.loggamma(w) - mp.mpf("0.5") * mp.log(2 * mp.pi)
            if spec.q == 1:
                arch += mp.log(-1j * (z_val - mp.mpc(0, "0.5"))) + mp.log(-1j * (z_val + mp.mpc(0, "0.5")))
            p_sum = mp.mpc(0)
            for n, p in vm:
                if p not in prime_logs:
                    prime_logs[p] = mp.log(p)
                c = mp.conj(conv.mp_chi_val(spec, n))
                if c != 0:
                    p_sum += (prime_logs[p] / (mp.sqrt(n) * mp.log(n))) * c * (mp.mpf(n) ** (1j * z_val))
            return arch + p_sum - (1j * z_val / 2) * mp.log(mp.mpf(spec.q) / (2 * mp.pi))

        diff_den = mp.exp(deninger_log_det_prime_only(z_D) - deninger_log_det_prime_only(z_D0))
        rhs_den = (u * conv.completed_Lambda_mp(spec, mp.mpf("0.5") + 1j * z_D)) / (
            u * conv.completed_Lambda_mp(spec, mp.mpf("0.5") + 1j * z_D0)
        )
        deninger_rel_err = float(abs(diff_den - rhs_den) / abs(rhs_den))

        B_real_str = mp.nstr(mp.re(B_direct), 50)
        B_imag_str = mp.nstr(mp.im(B_direct), 20)
        B_cauchy_diff = float(abs(B_direct - B_cauchy))
        B_L_diff_f = float(B_L_diff)

    return {
        "T_zeros": T_zeros,
        "num_pos_zeros": len(pos_z),
        "num_neg_zeros": len(neg_z),
        "K_tail": K_tail,
        "work_dps": work_dps,
        "B_chi_real": B_real_str,
        "B_chi_imag": B_imag_str,
        "B_chi_vs_cauchy_diff": B_cauchy_diff,
        "B_chi_vs_minus_Im_Lprime_over_L_diff": B_L_diff_f,
        "test_points": point_results,
        "truncation_convergence": trunc_conv,
        "deninger_prime_only_zD_vs_zD0_rel_err": deninger_rel_err,
    }


# ---------------------------------------------------------------------------
# GUE Nearest-Neighbor Spacing Statistics
# ---------------------------------------------------------------------------

def compute_gue_spacing_stats(
    spec: conv.CharacterSpec,
    zeros: Sequence[mp.mpf],
    branch_consts: Dict[str, mp.mpf],
    branch: str = "positive",
) -> Dict[str, object]:
    """
    Unfold eigenvalues gamma_1 < ... < gamma_N using the smooth semiclassical
    Weyl counting function bar{N}_pm(H_chi, |gamma|), compute nearest-neighbor
    spacings s_n = u_{n+1} - u_n, and compare against GUE Wigner surmise,
    GOE Wigner surmise, and Poisson.
    """
    c_branch = float(branch_consts["c_plus"] if branch == "positive" else branch_consts["c_minus"])
    q = spec.q
    a = spec.a

    def n_smooth(t: float) -> float:
        # Exact smooth archimedean phase + branch constant c_pm(chi)
        with mp.workdps(25):
            tm = mp.mpf(t)
            if q == 1:
                arch = (-tm / 2 * mp.log(mp.pi) + mp.im(mp.loggamma(mp.mpc("0.25", tm / 2))) + mp.pi) / mp.pi
                return float(arch)  # c_arch=7/8 already built into exact archimedean phase+pi
            else:
                arch = (tm / 2 * mp.log(mp.mpf(q) / mp.pi) + mp.im(mp.loggamma(mp.mpc((0.5 + a) / 2, tm / 2)))) / mp.pi
                c_shift = float(branch_consts["delta_half_to_2_over_pi"]) * (1.0 if branch == "positive" else -1.0)
                return float(arch) + c_shift

    mags = sorted(abs(float(g)) for g in zeros)
    unfolded = np.array([n_smooth(g) for g in mags], dtype=float)
    spacings_raw = np.diff(unfolded)
    mean_raw = float(np.mean(spacings_raw))
    spacings = spacings_raw / mean_raw  # unit-mean unfolded spacings

    var_emp = float(np.var(spacings, ddof=1))
    min_s = float(np.min(spacings))
    max_s = float(np.max(spacings))
    q_25, q_50, q_75 = [float(x) for x in np.percentile(spacings, [25, 50, 75])]

    def cdf_gue_wigner(s: np.ndarray) -> np.ndarray:
        s = np.asarray(s, dtype=float)
        return np.vectorize(lambda x: math.erf(2.0 * x / math.sqrt(math.pi)) - (4.0 * x / math.pi) * math.exp(-4.0 * x * x / math.pi))(s)

    def cdf_goe_wigner(s: np.ndarray) -> np.ndarray:
        s = np.asarray(s, dtype=float)
        return 1.0 - np.exp(-math.pi * s * s / 4.0)

    def cdf_poisson(s: np.ndarray) -> np.ndarray:
        s = np.asarray(s, dtype=float)
        return 1.0 - np.exp(-s)

    ks_gue = stats.kstest(spacings, cdf_gue_wigner)
    ks_goe = stats.kstest(spacings, cdf_goe_wigner)
    ks_poi = stats.kstest(spacings, cdf_poisson)

    return {
        "branch": branch,
        "num_eigenvalues": len(mags),
        "num_spacings": len(spacings),
        "first_zero": mags[0],
        "last_zero": mags[-1],
        "mean_raw_unfolded_spacing": mean_raw,
        "variance_unit_mean": var_emp,
        "theoretical_variance": {
            "GUE_wigner_surmise": 3.0 * math.pi / 8.0 - 1.0,
            "GOE_wigner_surmise": 4.0 / math.pi - 1.0,
            "Poisson": 1.0,
        },
        "quantiles_25_50_75": [q_25, q_50, q_75],
        "min_spacing": min_s,
        "max_spacing": max_s,
        "ks_vs_GUE_wigner": {"statistic": float(ks_gue.statistic), "pvalue": float(ks_gue.pvalue)},
        "ks_vs_GOE_wigner": {"statistic": float(ks_goe.statistic), "pvalue": float(ks_goe.pvalue)},
        "ks_vs_Poisson": {"statistic": float(ks_poi.statistic), "pvalue": float(ks_poi.pvalue)},
    }


def main() -> None:
    t_start = time.time()
    results: Dict[str, object] = {
        "module": "10_berry_keating_semiclassical_gue",
        "weyl_counting": {},
        "spectral_determinant": {},
        "gue_spacing_stats": {},
    }

    # 1. Semiclassical Weyl Counting Law up to T = 100
    weyl_chars = ["zeta", "chi_m4", "chi_5_1", "chi_7_1"]
    T_grid = [20.0, 40.0, 60.0, 80.0, 100.0]
    for name in weyl_chars:
        spec = conv.CHARACTERS[name]
        bconsts = compute_weyl_branch_constants(spec, dps=55)
        pos_100, neg_100 = find_zeros_certified(spec, -100.0, 100.0, step=0.08, target_dps=25)

        t_rows = []
        for T in T_grid:
            emp_p = sum(1 for g in pos_100 if float(g) <= T)
            emp_m = sum(1 for g in neg_100 if float(g) >= -T)
            ap = exact_weyl_and_S(spec, T, bconsts, dps=35)
            exact_p_int = int(round(float(ap["N_plus_exact"])))
            exact_m_int = int(round(float(ap["N_minus_exact"])))
            assert abs(float(ap["N_plus_exact"]) - exact_p_int) < 1e-8, f"{name} T={T} N+={ap['N_plus_exact']}"
            assert abs(float(ap["N_minus_exact"]) - exact_m_int) < 1e-8, f"{name} T={T} N-={ap['N_minus_exact']}"
            assert emp_p == exact_p_int, f"Missed positive zero for {name} up to T={T}: {emp_p} != {exact_p_int}"
            assert emp_m == exact_m_int, f"Missed negative zero for {name} down to -T=-{T}: {emp_m} != {exact_m_int}"

            n_p_sm = float(ap["N_plus_smooth"])
            n_m_sm = float(ap["N_minus_smooth"])
            t_rows.append({
                "T": T,
                "empirical_N_plus": emp_p,
                "empirical_N_minus": emp_m,
                "empirical_N_total": emp_p + emp_m,
                "empirical_asymmetry_N_plus_minus_N_minus": emp_p - emp_m,
                "weyl_smooth_N_plus": n_p_sm,
                "weyl_smooth_N_minus": n_m_sm,
                "remainder_N_plus_minus_smooth": emp_p - n_p_sm,
                "remainder_N_minus_minus_smooth": emp_m - n_m_sm,
                "S_plus_exact": float(ap["S_plus"]),
                "S_minus_exact": float(ap["S_minus"]),
                "exact_arg_principle_N_plus": float(ap["N_plus_exact"]),
                "exact_arg_principle_N_minus": float(ap["N_minus_exact"]),
                "total_remainder_vs_smooth": (emp_p + emp_m) - (n_p_sm + n_m_sm),
            })

        results["weyl_counting"][name] = {
            "q": spec.q,
            "a": spec.a,
            "is_real": spec.is_real,
            "c_arch": float(bconsts["c_arch"]),
            "delta_arg_L_half_to_2_over_pi": float(bconsts["delta_half_to_2_over_pi"]),
            "c_plus": float(bconsts["c_plus"]),
            "c_minus": float(bconsts["c_minus"]),
            "c_plus_str": mp.nstr(bconsts["c_plus"], 30),
            "c_minus_str": mp.nstr(bconsts["c_minus"], 30),
            "T_grid": t_rows,
        }
        print(f"[Weyl] {name}: certified N+(100)={len(pos_100)}, N-(100)={len(neg_100)}, "
              f"c_+={float(bconsts['c_plus']):.6f}, c_-={float(bconsts['c_minus']):.6f}")

    # 2. 40+ Digit Zeta-Regularized Spectral Determinant Identity
    for name in ["zeta", "chi_m4", "chi_5_1"]:
        spec = conv.CHARACTERS[name]
        det_rep = verify_spectral_determinant_40d(spec, T_zeros=100.0, K_tail=56, work_dps=145)
        results["spectral_determinant"][name] = det_rep
        max_rel = max(tp["rel_err"] for tp in det_rep["test_points"])
        min_dig = min(tp["digits_verified"] for tp in det_rep["test_points"])
        print(f"[Det_zeta] {name}: B_chi={det_rep['B_chi_real'][:24]}, "
              f"max_rel_err={max_rel:.3e} (>={min_dig} digits), "
              f"deninger_rel_err={det_rep['deninger_prime_only_zD_vs_zD0_rel_err']:.3e}")

    # Also compute B_chi for chi_7_1 as reference in spectral_determinant_B_chi_summary
    with mp.workdps(60):
        spec7 = conv.CHARACTERS["chi_7_1"]
        B7 = mp.diff(lambda z: mp.log(conv.xi_chi_mp(spec7, z)), mp.mpf(0))
        L7 = conv.dirichlet_L_mp(spec7, mp.mpf("0.5"))
        Lp7 = mp.diff(lambda s: conv.dirichlet_L_mp(spec7, s), mp.mpf("0.5"))
        results["spectral_determinant"]["chi_7_1_B_chi"] = {
            "B_chi_real": mp.nstr(mp.re(B7), 50),
            "B_chi_imag": mp.nstr(mp.im(B7), 20),
            "B_chi_vs_minus_Im_Lprime_over_L_diff": float(abs(B7 - (-mp.im(Lp7 / L7)))),
        }

    # 3. GUE Nearest-Neighbor Spacing Statistics (first 200 positive zeros of zeta and chi_5_1, plus negative chi_5_1)
    # zeta: T=400 yields ~202 positive zeros; chi_5_1: T=268 yields ~201 pos and ~201 neg zeros
    gue_targets = [
        ("zeta", 400.0, "positive"),
        ("chi_5_1", 268.0, "positive"),
        ("chi_5_1", 268.0, "negative"),
    ]
    for name, T_span, br in gue_targets:
        spec = conv.CHARACTERS[name]
        bconsts = compute_weyl_branch_constants(spec, dps=40)
        if br == "positive":
            pos_z, _ = find_zeros_certified(spec, 0.0, T_span, step=0.07, target_dps=20)
            ap = exact_weyl_and_S(spec, T_span, bconsts, dps=30)
            assert len(pos_z) == int(round(float(ap["N_plus_exact"])))
            use_z = pos_z[:200]
            key = f"{name}_pos_200"
        else:
            _, neg_z = find_zeros_certified(spec, -T_span, 0.0, step=0.07, target_dps=20)
            ap = exact_weyl_and_S(spec, T_span, bconsts, dps=30)
            assert len(neg_z) == int(round(float(ap["N_minus_exact"])))
            use_z = neg_z[:200]
            key = f"{name}_neg_200"
        gstats = compute_gue_spacing_stats(spec, use_z, bconsts, branch=br)
        results["gue_spacing_stats"][key] = gstats
        print(f"[GUE] {key}: N={gstats['num_eigenvalues']}, var={gstats['variance_unit_mean']:.4f}, "
              f"KS(GUE)={gstats['ks_vs_GUE_wigner']['statistic']:.4f} (p={gstats['ks_vs_GUE_wigner']['pvalue']:.3f}), "
              f"KS(Poi)={gstats['ks_vs_Poisson']['statistic']:.4f} (p={gstats['ks_vs_Poisson']['pvalue']:.2e})")

    results["runtime_seconds"] = round(time.time() - t_start, 2)
    out_path = OUT_DIR / "weyl_det_results.json"
    out_path.write_text(json.dumps(results, indent=2) + "\n")
    print(f"Saved {out_path} in {results['runtime_seconds']}s")


if __name__ == "__main__":
    main()
