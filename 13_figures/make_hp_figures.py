#!/usr/bin/env python3
"""
Render eight figures from module JSON and dense plotting arrays. The default
replays the released cache. Use --recompute for numerical regeneration.
See README.md for panel provenance, scope and isolated output commands.

  1. fig_flagship_concrete_l2_dirac_potentials.{pdf,png}
  2. fig0_why_rh_holds_krein_ghost_bifurcation.{pdf,png}
  3. fig1_alpoge_to_hp_functor.{pdf,png}
  4. fig2_prime_only_spectra_zeta_and_dirichlet.{pdf,png}
  5. fig3_hermite_biehler_and_de_branges_phase.{pdf,png}
  6. fig4_canonical_hamiltonian_and_screw_kernel.{pdf,png}
  7. fig5_fejer_weil_multiplicity_and_suzuki_simplicity.{pdf,png}
  8. fig6_dedekind_abelian_spectral_splitting.{pdf,png}
"""

from __future__ import annotations

import os

# Enforce single-threaded BLAS & isolated matplotlib cache before imports
os.environ.setdefault("VECLIB_MAXIMUM_THREADS", "1")
os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
os.environ.setdefault("OMP_NUM_THREADS", "1")

import argparse
import hashlib
from importlib.metadata import version
import json
import math
import sys
import time
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Tuple

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import matplotlib.patches as mpatches
from matplotlib.lines import Line2D
import numpy as np
import scipy.linalg as la
from scipy.optimize import brentq
from scipy.linalg import toeplitz

# ---------------------------------------------------------------------------
# Paths
# ---------------------------------------------------------------------------
FIG_DIR = Path(__file__).resolve().parent
ROOT_DIR = FIG_DIR.parent
CACHE_PATH = FIG_DIR / "hp_figures_cache.json"
OUTPUT_DIR = FIG_DIR

JSON_PATHS = {
    "01": ROOT_DIR / "01_alpoge_grh_architecture" / "landau_dichotomy_results.json",
    "02": ROOT_DIR / "02_positivity_transfer_functor" / "positivity_transfer.json",
    "03": ROOT_DIR / "03_weil_gns_dilation_operator" / "weil_matrix_results.json",
    "04": ROOT_DIR / "04_multiplicity_obstruction_and_fock_lift" / "multiplicity_results.json",
    "05": ROOT_DIR / "05_hermite_biehler_de_branges" / "hb_phase_results.json",
    "06": ROOT_DIR / "06_canonical_dirac_hamiltonians" / "canonical_hamiltonians.json",
    "07": ROOT_DIR / "07_suzuki_compressions_simplicity" / "suzuki_simplicity.json",
    "08": ROOT_DIR / "08_connes_adelic_spectral_triple" / "adelic_dedekind_results.json",
    "09": ROOT_DIR / "09_prime_only_spectral_numerics" / "prime_eigenvalues.json",
    "10": ROOT_DIR / "10_berry_keating_semiclassical_gue" / "weyl_det_results.json",
    "15": ROOT_DIR / "15_explanatory_krein_ghost_operator" / "krein_ghost_results.json",
    "16": ROOT_DIR / "16_concrete_l2_dirac_schrodinger" / "concrete_l2_results.json",
}

for _mod in (
    "00_shared_spec",
    "01_alpoge_grh_architecture",
    "06_canonical_dirac_hamiltonians",
    "10_berry_keating_semiclassical_gue",
    "15_explanatory_krein_ghost_operator",
    "16_concrete_l2_dirac_schrodinger",
):
    _p = str(ROOT_DIR / _mod)
    if _p not in sys.path:
        sys.path.insert(0, _p)

# ---------------------------------------------------------------------------
# Colorblind-Safe Academic Palette (Okabe-Ito + Annals/Nature-inspired)
# ---------------------------------------------------------------------------
PAL = {
    "navy": "#0b3c6d",      # Primary / zeta
    "sky": "#0072b2",       # Secondary blue / chi_5_real
    "teal": "#009e73",      # Okabe-Ito bluish-green / chi_m4 / admissible shield
    "orange": "#e69f00",    # Okabe-Ito amber-orange / chi_7_1 / highlight
    "vermilion": "#d55e00", # Okabe-Ito vermilion / blow-up / ghost / perturbation
    "crimson": "#b91c1c",   # Deep red / alert / ghost boundary
    "purple": "#7e22ce",    # Rich violet / complex chi_5_1 / chiral mass
    "magenta": "#cc79a7",   # Okabe-Ito reddish-purple / chi_m3 / conjugate pair
    "slate": "#334155",     # Neutral dark / asymptotics
    "muted": "#64748b",     # Subtle guides / reference
    "pale_green": "#dcfce7",
    "pale_red": "#fee2e2",
    "pale_blue": "#dbeafe",
    "pale_amber": "#fef3c7",
}


def setup_pub_style() -> None:
    """Configure crisp STIX/serif publication typography and constrained layout."""
    plt.rcParams.update({
        "font.family": "serif",
        "font.serif": ["STIX Two Text", "STIXGeneral", "DejaVu Serif", "Times New Roman"],
        "mathtext.fontset": "stix",
        "font.size": 9.5,
        "axes.titlesize": 10.2,
        "axes.titleweight": "bold",
        "axes.labelsize": 9.5,
        "xtick.labelsize": 8.6,
        "ytick.labelsize": 8.6,
        "legend.fontsize": 7.8,
        "legend.frameon": True,
        "legend.framealpha": 0.92,
        "legend.edgecolor": "#cbd5e1",
        "axes.linewidth": 0.85,
        "axes.edgecolor": "#334155",
        "xtick.direction": "in",
        "ytick.direction": "in",
        "xtick.top": True,
        "ytick.right": True,
        "xtick.major.size": 3.8,
        "ytick.major.size": 3.8,
        "xtick.minor.size": 2.0,
        "ytick.minor.size": 2.0,
        "xtick.major.width": 0.75,
        "ytick.major.width": 0.75,
        "grid.color": "#94a3b8",
        "grid.linestyle": ":",
        "grid.linewidth": 0.55,
        "grid.alpha": 0.38,
        "lines.linewidth": 1.65,
        "pdf.fonttype": 42,
        "ps.fonttype": 42,
        "savefig.dpi": 300,
        "savefig.bbox": "tight",
        "savefig.pad_inches": 0.06,
    })


def load_json(key: str) -> Dict[str, Any]:
    with open(JSON_PATHS[key], "r", encoding="utf-8") as fp:
        return json.load(fp)


def save_figure(fig: plt.Figure, stem: str) -> None:
    pdf_path = OUTPUT_DIR / f"{stem}.pdf"
    png_path = OUTPUT_DIR / f"{stem}.png"
    fig.savefig(pdf_path, format="pdf")
    fig.savefig(png_path, format="png", dpi=300)
    print(f"[saved] {pdf_path.name} + {png_path.name}")
    plt.close(fig)


# ---------------------------------------------------------------------------
# Dense Curve Cache Generator (strictly cross-checked against module JSONs)
# ---------------------------------------------------------------------------
def _find_zeros_fp(spec: Any, t_min: float, t_max: float, step: float = 0.06) -> Tuple[List[float], List[float]]:
    import mpmath as mp
    import conventions as conv
    import semiclassical_weyl_det as m10

    with mp.workdps(30):
        u_arg_f = float(mp.arg(conv._eps_inv_sqrt_mp(spec)))

    def scan(a: float, b: float) -> List[float]:
        n_pts = int(math.ceil((b - a) / step))
        xs = np.linspace(a, b, n_pts + 1)
        vals = [m10._Z_real_fp(spec, float(x), u_arg_f) for x in xs]
        roots: List[float] = []
        for k in range(len(xs) - 1):
            if vals[k] == 0.0:
                roots.append(float(xs[k]))
            elif vals[k] * vals[k + 1] < 0.0:
                r = brentq(lambda t: m10._Z_real_fp(spec, t, u_arg_f), float(xs[k]), float(xs[k + 1]), xtol=1e-12)
                roots.append(float(r))
        return roots

    if spec.is_real:
        pos = [r for r in scan(0.0, max(abs(t_min), abs(t_max))) if r > 1e-8]
        return (
            [r for r in pos if t_min <= r <= t_max],
            sorted([-r for r in pos if t_min <= -r <= t_max], reverse=True),
        )
    pos = [r for r in scan(0.0, max(0.0, t_max)) if r > 1e-8] if t_max > 0 else []
    neg = [r for r in scan(min(0.0, t_min), 0.0) if r < -1e-8] if t_min < 0 else []
    return pos, sorted(neg, reverse=True)


def build_or_load_cache(force_recompute: bool = False) -> Dict[str, Any]:
    if not force_recompute:
        print(f"[cache] Replaying released arrays from {CACHE_PATH.name}")
        with open(CACHE_PATH, "r", encoding="utf-8") as fp:
            return json.load(fp)

    print("[cache] Generating dense curves & verifying against sibling JSONs...")
    t0 = time.time()

    import mpmath as mp
    import conventions as conv
    import alpoge_landau_bridge as m01
    import canonical_hamiltonian_kgl as kgl
    import semiclassical_weyl_det as m10
    import krein_ghost_hp_operator as m15
    import concrete_l2_hamiltonians as m16

    d01 = load_json("01")
    d06 = load_json("06")
    d10 = load_json("10")
    d15 = load_json("15")
    d16 = load_json("16")

    cache: Dict[str, Any] = {}

    # 1. Module 16 + Module 06 dense L^2 Dirac, Witten SUSY, causal locality, and KGL Hamiltonian
    kgl_res: Dict[str, Any] = {}
    gauges: Dict[str, Any] = {}
    m_dense: Dict[str, Any] = {}
    psi_dense: Dict[str, Any] = {}
    t_psi = np.linspace(0.0, 2.5, 401)

    for cname in ("zeta", "chi_m4", "chi_5_1"):
        spec = conv.CHARACTERS[cname]
        kr = kgl.solve_kgl_and_reconstruct_hamiltonian(spec, L=kgl.R_MAX, N=1600, delta=kgl.DELTA_BSPLINE, T_limit=kgl.TWO_T_MAX)
        ga = m16.compute_iwasawa_dirac_gauge(spec, kr, delta=kgl.DELTA_BSPLINE)
        kgl_res[cname] = kr
        gauges[cname] = ga

        # Cross-check against d16 JSON samples
        for s_row in d16["part_a_l2_dirac_and_susy"][cname]["samples"]:
            idx = int(np.argmin(np.abs(ga["s_grid"] - s_row["s"])))
            assert abs(float(ga["v1_arr"][idx]) - s_row["v1_dirac"]) < 1e-10
            assert abs(float(ga["v2_arr"][idx]) - s_row["v2_dirac"]) < 1e-10

        # Dense Psi_chi(t) on [0, 2.5]
        psi_vals = kgl.suzuki_screw_function(spec, t_psi, max_T=kgl.TWO_T_MAX)
        for s_row in d06["characters"][cname]["screw_function_Psi"]["samples"]:
            if 0.0 <= s_row["t"] <= 2.5:
                idx = int(np.argmin(np.abs(t_psi - s_row["t"])))
                if abs(t_psi[idx] - s_row["t"]) < 1e-10:
                    assert abs(float(psi_vals[idx].real) - s_row["re"]) < 1e-10
                    assert abs(float(psi_vals[idx].imag) - s_row["im"]) < 1e-10
        psi_dense[cname] = {
            "t": t_psi.tolist(),
            "re": psi_vals.real.tolist(),
            "im": psi_vals.imag.tolist(),
        }

        # Dense M_chi(t) on t in [0, 2.5]
        tau_g = kr["tau_grid"]
        Mn = kr["M_node_list"]
        t_m = np.linspace(0.0, 2.5, 401)
        m11 = np.interp(t_m, tau_g, Mn[:, 0, 0])
        m12 = np.interp(t_m, tau_g, Mn[:, 0, 1])
        m22 = np.interp(t_m, tau_g, Mn[:, 1, 1])
        det_m = m11 * m22 - m12 ** 2
        for s_row in d06["characters"][cname]["kgl_reconstruction"]["M_chi_samples_on_t_0_2p5"]:
            idx = int(np.argmin(np.abs(t_m - s_row["t"])))
            assert abs(float(m11[idx]) - s_row["m11"]) < 1e-8
        m_dense[cname] = {
            "t": t_m.tolist(),
            "m11": m11.tolist(),
            "m12": m12.tolist(),
            "m22": m22.tolist(),
            "det": det_m.tolist(),
        }

    # Subsample 401 points for s in [0, 2.3] (every 4th point of 1601)
    idx_sub = np.arange(0, 1601, 4)
    cache["l2_part_a"] = {
        cname: {
            "s": gauges[cname]["s_grid"][idx_sub].tolist(),
            "w": gauges[cname]["w_arr"][idx_sub].tolist(),
            "U_plus": gauges[cname]["U_plus"][idx_sub].tolist(),
            "U_minus": gauges[cname]["U_minus"][idx_sub].tolist(),
            "v1": gauges[cname]["v1_arr"][idx_sub].tolist(),
            "v2": gauges[cname]["v2_arr"][idx_sub].tolist(),
            "s2_horizon": float(gauges[cname]["s2_horizon"]),
        }
        for cname in ("zeta", "chi_m4", "chi_5_1")
    }
    cache["m06_psi_dense"] = psi_dense
    cache["m06_M_dense"] = m_dense

    # KGL N-grid convergence (for Fig 4c inset)
    kgl_n_conv = {}
    z_conv = np.array([1.2 + 0.5j, 2.3 + 0.4j, -3.1 + 0.7j])
    for cname in ("zeta", "chi_m4", "chi_5_1"):
        spec = conv.CHARACTERS[cname]
        rows_n = []
        for N_val in (100, 200, 400, 800, 1600):
            kr_n = kgl.solve_kgl_and_reconstruct_hamiltonian(spec, L=kgl.R_MAX, N=N_val, delta=kgl.DELTA_BSPLINE, T_limit=kgl.TWO_T_MAX)
            u_n = kr_n["r_grid"]
            E_kgl_n = np.exp(-1j * kgl.R_MAX * z_conv / 2.0) * (
                1.0 + np.sum(kr_n["wN"][None, :] * kr_n["g_L"][None, :] * np.exp(1j * z_conv[:, None] * u_n[None, :]), axis=1)
            )
            _, E_ode_n, _ = kgl.propagate_canonical_ode(kr_n["M_mid_list"], kr_n["dt_list"], kr_n["Phi_L"], z_conv)
            rel_ode_kgl = float(np.max(np.abs(E_kgl_n - E_ode_n) / np.abs(E_kgl_n)))
            rows_n.append({"N": N_val, "fredholm_res": float(kr_n["res_full"]), "ode_vs_kgl_rel": rel_ode_kgl})
        kgl_n_conv[cname] = rows_n
    cache["m06_kgl_n_conv"] = kgl_n_conv

    # 2. Module 16 Part B dense causal light-cone deviations for P in {1,2,3,5,13} vs P=148
    spec_z = conv.CHARACTERS["zeta"]
    diffs = np.linspace(0.0, kgl.R_MAX, 1601)
    k_arch, _ = m16.kgl_accelerant_with_prime_cutoff(spec_z, diffs, P_cutoff=1, delta=kgl.DELTA_BSPLINE, T_limit=kgl.TWO_T_MAX)
    vm_148 = conv.von_mangoldt_table(148)
    pots_b: Dict[int, Dict[str, Any]] = {}
    for P in (1, 2, 3, 5, 13, 148):
        k_p = k_arch.copy()
        for n, p in vm_148:
            if n > P:
                break
            xn = math.log(n)
            lam = math.log(p)
            k_p -= (lam / math.sqrt(n)) * (
                kgl.eval_bspline_cubic(xn - diffs, kgl.DELTA_BSPLINE)
                + kgl.eval_bspline_cubic(-xn - diffs, kgl.DELTA_BSPLINE)
            )
        pots_b[P] = m16.solve_causal_potential_from_accelerant(k_p, L=kgl.R_MAX, N=1600, is_real=True)

    s_b = pots_b[148]["s_grid"]
    # Store dense s in [0, 1.45] (indices 0..506, step 2)
    causal_dev: Dict[str, Any] = {"s": s_b[:520:2].tolist(), "cutoffs": {}}
    for P in (1, 2, 3, 5, 13):
        M_com = min(int(pots_b[P]["M_pd"]), int(pots_b[148]["M_pd"]))
        dv = np.full(len(s_b), np.nan)
        dv[: M_com + 1] = np.abs(pots_b[P]["v2_kgl"][: M_com + 1] - pots_b[148]["v2_kgl"][: M_com + 1])
        n_next = min(n for n, _ in vm_148 if n > P)
        s_horiz = 0.5 * (math.log(n_next) - kgl.DELTA_BSPLINE)
        causal_dev["cutoffs"][str(P)] = {
            "n_next": n_next,
            "s_horizon": s_horiz,
            "s_pd_breakdown": pots_b[P]["s_pd_breakdown"],
            "abs_diff": [None if np.isnan(x) else float(x) for x in dv[:520:2]],
        }
    cache["l2_part_b_causal"] = causal_dev

    # 3. Module 16 Part C dense soliton blow-up curves (true + quartet delta0 in {0.15, 0.30, 0.50})
    T_lim_c, L_c, N_c = 8.0, 7.6, 520
    dr_c = L_c / N_c
    r_c = np.linspace(0.0, L_c, N_c + 1)
    kr_c = kgl.solve_kgl_and_reconstruct_hamiltonian(spec_z, L=L_c, N=N_c, delta=0.4, T_limit=T_lim_c)
    K_base = kr_c["K_matrix"]
    k_base = kr_c["k_pos"]

    def min_eig_M(K_mat: np.ndarray, M: int) -> float:
        w = np.ones(M + 1) * dr_c
        w[0] *= 0.5
        w[-1] *= 0.5
        sw = np.sqrt(w)
        H = np.eye(M + 1) + sw[:, None] * K_mat[: M + 1, : M + 1] * sw[None, :]
        H = 0.5 * (H + H.conj().T)
        return float(np.linalg.eigvalsh(H)[0])

    def bhat(z: complex) -> complex:
        w = z * 0.4 / 4.0
        return 1.0 + 0j if abs(w) < 1e-14 else (np.sin(w) / w) ** 4

    M_scan = sorted(set(list(range(8, N_c + 1, 10)) + [N_c]))
    true_curve = [{"s": float(0.5 * r_c[M]), "min_eig": min_eig_M(K_base, M)} for M in M_scan]

    quartet_curves = []
    blowup_U_curve = None
    for idx_q, d0 in enumerate((0.15, 0.30, 0.50)):
        zp, zm = 3.0 + 1j * d0, 3.0 - 1j * d0
        dk = bhat(zp) * np.exp(1j * zp * r_c) + bhat(zm) * np.exp(1j * zm * r_c)
        dk = (dk + np.conj(dk)).real.astype(complex)
        K_pert = (K_base + toeplitz(dk, np.conj(dk))).real.astype(complex)
        k_pert = (k_base + dk).real.astype(complex)
        ref_row = d16["part_c_soliton_vs_alpoge"]["soliton_perturbations"]["quartet"][idx_q]
        sc_ref = ref_row["s_c"]
        Mc_approx = int(round(2.0 * sc_ref / dr_c))
        M_dense = sorted(set(M_scan + list(range(max(2, Mc_approx - 18), min(N_c, Mc_approx + 18) + 1))))
        pts = [{"s": float(0.5 * r_c[M]), "min_eig": min_eig_M(K_pert, M)} for M in M_dense]
        assert abs(pts[-1]["min_eig"] - ref_row["min_eig_at_L"]) < 1e-10
        quartet_curves.append({"delta0": d0, "s_c": sc_ref, "points": pts})

        # Compute dense U_plus blowup around s_c for delta0 = 0.30
        if abs(d0 - 0.30) < 1e-12:
            ds_c = 0.5 * dr_c
            def gamma_M(M: int) -> float:
                w = np.ones(M + 1) * dr_c
                w[0] *= 0.5
                w[-1] *= 0.5
                A = np.eye(M + 1) + K_pert[: M + 1, : M + 1] * w[None, :]
                return float(np.linalg.solve(A.real, -k_pert[: M + 1].real)[-1])

            left_idx = list(range(max(4, Mc_approx - 45), Mc_approx))
            right_idx = list(range(Mc_approx + 1, min(N_c, Mc_approx + 45)))
            sides = []
            for side_idx in (left_idx, right_idx):
                w_s = np.array([2.0 * gamma_M(M) for M in side_idx])
                dw_s = np.gradient(w_s, ds_c, edge_order=2)
                Up_s = w_s ** 2 + dw_s
                sides.append({"s": (0.5 * r_c[side_idx]).tolist(), "U_plus": Up_s.tolist()})
            blowup_U_curve = {"delta0": d0, "s_c": sc_ref, "left": sides[0], "right": sides[1]}

    cache["l2_part_c"] = {
        "true_curve": true_curve,
        "quartet": quartet_curves,
        "blowup_U_0p30": blowup_U_curve,
    }

    # 4. Module 15 dense 71-point Krein-ghost bifurcation trajectories
    m15_dense = {}
    d0_grid = np.linspace(0.0, 0.35, 71)
    for cname in ("zeta", "chi_m4", "chi_5_1"):
        spec = conv.CHARACTERS[cname]
        g0, basis = m15.ZERO_FREE_CARRIER_BASES[cname]
        G_raw, A_raw, _ = m15.assemble_carrier_matrices(spec, 7.5, basis, env_power=3)
        Gt = 0.5 * (G_raw + G_raw.conj().T)
        At = 0.5 * (A_raw + A_raw.conj().T)
        trace_pts = []
        for d0 in d0_grid:
            if d0 == 0.0:
                Gp, Ap = Gt, At
            else:
                zp, zm = g0 + 1j * float(d0), g0 - 1j * float(d0)
                vp = np.array([m15.phi_carrier_hat(w, p, zp, 7.5, 3) for w, p in basis])
                vm = np.array([m15.phi_carrier_hat(w, p, zm, 7.5, 3) for w, p in basis])
                dG = np.outer(vp, vm.conj()) + np.outer(vm, vp.conj())
                dA = zp * np.outer(vp, vm.conj()) + zm * np.outer(vm, vp.conj())
                Gp = 0.5 * ((Gt + dG) + (Gt + dG).conj().T)
                Ap = 0.5 * ((At + dA) + (At + dA).conj().T)
            eg = np.linalg.eigvalsh(Gp)
            ew = la.eigvals(Ap, Gp)
            re_near = sorted([float(z.real) for z in ew if abs(z.imag) <= 1e-7 and 5.0 <= z.real <= 25.0])
            cplx = sorted([[float(z.real), float(z.imag)] for z in ew if abs(z.imag) > 1e-7], key=lambda pr: -pr[1])
            trace_pts.append({
                "delta0": float(d0),
                "lambda_min_G": float(eg[0]),
                "real_window": re_near,
                "complex_pairs": cplx,
            })
        # Cross-check vs d15 sample_points
        ref_pts = d15["experiment_2_ghost_deformation"]["krein_bifurcation"][cname]["dense_trace_summary"]["sample_points"]
        for rp in ref_pts:
            idx = int(np.argmin(np.abs(d0_grid - rp["delta0"])))
            assert abs(trace_pts[idx]["lambda_min_G"] - rp["lambda_min_G"]) < 1e-11
        m15_dense[cname] = {
            "gamma0": g0,
            "delta_sign_flip": d15["experiment_2_ghost_deformation"]["krein_bifurcation"][cname]["dense_trace_summary"]["delta_sign_flip"],
            "delta_hh": d15["experiment_2_ghost_deformation"]["krein_bifurcation"][cname]["dense_trace_summary"]["delta_hamiltonian_hopf"],
            "trace": trace_pts,
        }
    cache["m15_bifurcation"] = m15_dense

    # Dense ghost wavepacket drop 2*I(T*delta0)^2 across T in [4, 2800] for Fig 2(c)
    mp.mp.dps = 30
    T_shield_grid = np.geomspace(4.0, 2800.0, 120)
    ghost_curves = {}
    for d0 in (0.02, 0.05, 0.10, 0.20, 0.35):
        vals = []
        for Tv in T_shield_grid:
            iv = m15.odd_wavepacket_I_mp(mp.mpf(float(Tv)) * mp.mpf(str(d0)))
            val_mp = 2 * iv * iv
            vals.append(float(val_mp) if val_mp < mp.mpf("1e250") else None)
        ghost_curves[str(d0)] = vals
    cache["m15_ghost_drop"] = {"T": T_shield_grid.tolist(), "curves": ghost_curves}

    # 5. Module 01 dense empirical Riesz-ramp curve & dense Landau thresholds
    X_max = 100000
    vm_x = conv.von_mangoldt_table(X_max)
    ns_x = np.array([n for n, _ in vm_x], dtype=np.float64)
    lams_x = np.array([math.log(p) for _, p in vm_x], dtype=np.float64)
    xs_r = np.unique(np.concatenate([np.arange(4, 100, 2), np.geomspace(100, X_max, 260).astype(int)]))
    riesz_dense = {}
    for cname in ("zeta", "chi_m4", "chi_5_1"):
        spec = conv.CHARACTERS[cname]
        chis_x = np.array([spec.eval(n) for n, _ in vm_x], dtype=np.complex128)
        C_chi = float(m01.inequality_M_constant(spec.q, C0=1.0))
        riesz_dense[cname] = {}
        for k in (1, 2):
            fk = float(math.factorial(k))
            fkp1 = float(math.factorial(k + 1))
            ratios = []
            for xv in xs_r:
                m = ns_x <= xv
                pv = np.sum(lams_x[m] * chis_x[m] * ((1.0 - ns_x[m] / float(xv)) ** k)) / fk
                mn = (float(xv) / fkp1) if spec.q == 1 else 0.0
                nsq = abs(pv - mn) / math.sqrt(float(xv))
                ratios.append(float(nsq / (C_chi * (math.log(float(xv)) ** 2))))
            riesz_dense[cname][f"k_{k}"] = ratios
    cache["m01_riesz_dense"] = {"x": xs_r.tolist(), "ratios": riesz_dense}

    betas_dense = [0.515, 0.52, 0.535, 0.55, 0.575, 0.60, 0.65, 0.70, 0.77, 0.85, 0.92, 0.99]
    landau_dense = {}
    for cname in ("zeta", "chi_5_1"):
        q = conv.CHARACTERS[cname].q
        landau_dense[cname] = {}
        for g0 in (0.0, 14.1347, 50.0, 200.0):
            ys = [float(m01.solve_landau_exclusion_threshold(b0, g0, q, k=2, A=2, C0=1.0)["log10_Y_star"]) for b0 in betas_dense]
            landau_dense[cname][str(g0)] = ys
    # Cross-check vs d01 JSON
    for row in d01["landau_dichotomy"]["k_2"]["zeta"]["grid"]:
        if row["beta0"] in betas_dense:
            bi = betas_dense.index(row["beta0"])
            assert abs(landau_dense["zeta"][str(row["gamma0"])][bi] - row["log10_Y_star"]) < 1e-8
    cache["m01_landau_dense"] = {"betas": betas_dense, "curves": landau_dense}

    # 6. Module 05 / 06 Suzuki inner function |Theta_{chi, omega}(x + iy)|
    mp.mp.dps = 20
    xs_th = np.linspace(-15.0, 25.0, 201)
    omega = mp.mpf("0.5")
    theta_curves = {}
    for cname, y_list in (("chi_5_1", [0.0, 0.15, 0.50, 1.20]), ("zeta", [0.50])):
        spec = conv.CHARACTERS[cname]
        theta_curves[cname] = {}
        for yv in y_list:
            ym = mp.mpf(str(yv))
            mods = []
            for xv in xs_th:
                if abs(yv) == 0.0:
                    # On R, conj(xi_chi(x + i*omega)) == xi_chi(x - i*omega), so |Theta| == 1 identically
                    mods.append(1.0)
                    continue
                z = mp.mpc(mp.mpf(str(float(xv))), ym)
                if spec.q > 1 and abs(mp.mpf("0.5") + 1j * (z - 1j * omega) - 1) < mp.mpf("1e-12"):
                    z += mp.mpf("1e-12")
                num = kgl.xi_chi_safe(spec, z - 1j * omega)
                den = kgl.xi_chi_safe(spec, z + 1j * omega)
                mods.append(float(abs(num / den)))
            theta_curves[cname][f"{yv:.2f}"] = mods
    cache["m06_theta_curves"] = {"x": xs_th.tolist(), "curves": theta_curves}

    # 7. Module 10 Weyl staircases (T in [0, 100]) + GUE spacing arrays (first 200)
    weyl_dense = {}
    for cname in ("zeta", "chi_m4", "chi_5_1", "chi_7_1"):
        spec = conv.CHARACTERS[cname]
        bconsts = m10.compute_weyl_branch_constants(spec, dps=40)
        pz, nz = _find_zeros_fp(spec, -100.0, 100.0, step=0.06)
        # Verify exact match against d10 T_grid counts
        for row in d10["weyl_counting"][cname]["T_grid"]:
            Tv = row["T"]
            assert sum(1 for g in pz if g <= Tv) == row["empirical_N_plus"]
            assert sum(1 for g in nz if g >= -Tv) == row["empirical_N_minus"]
        Ts = np.linspace(1.5, 100.0, 200)
        cp = float(bconsts["c_plus"])
        cm = float(bconsts["c_minus"])
        q = spec.q
        sm_p = (Ts / (2.0 * math.pi)) * np.log(q * Ts / (2.0 * math.pi * math.e)) + cp
        sm_m = (Ts / (2.0 * math.pi)) * np.log(q * Ts / (2.0 * math.pi * math.e)) + cm
        weyl_dense[cname] = {
            "pos_zeros": pz,
            "neg_zeros_abs": sorted(abs(g) for g in nz),
            "T_smooth": Ts.tolist(),
            "N_smooth_plus": sm_p.tolist(),
            "N_smooth_minus": sm_m.tolist(),
        }
    cache["m10_weyl_dense"] = weyl_dense

    # GUE spacings for zeta_pos_200, chi_5_1_pos_200, chi_5_1_neg_200
    def unfolded_spacings(cname: str, T_span: float, branch: str) -> List[float]:
        spec = conv.CHARACTERS[cname]
        bc = m10.compute_weyl_branch_constants(spec, dps=40)
        pz, nz = _find_zeros_fp(spec, -T_span if branch == "negative" else 0.0, T_span if branch == "positive" else 0.0, step=0.06)
        use_z = pz[:200] if branch == "positive" else nz[:200]
        q, a = spec.q, spec.a
        c_shift = float(bc["delta_half_to_2_over_pi"]) * (1.0 if branch == "positive" else -1.0)
        mags = sorted(abs(g) for g in use_z)
        unf = []
        with mp.workdps(25):
            for g in mags:
                tm = mp.mpf(g)
                if q == 1:
                    arch = (-tm / 2 * mp.log(mp.pi) + mp.im(mp.loggamma(mp.mpc("0.25", tm / 2))) + mp.pi) / mp.pi
                    unf.append(float(arch))
                else:
                    arch = (tm / 2 * mp.log(mp.mpf(q) / mp.pi) + mp.im(mp.loggamma(mp.mpc((0.5 + a) / 2, tm / 2)))) / mp.pi
                    unf.append(float(arch) + c_shift)
        sp_raw = np.diff(np.array(unf))
        sp = sp_raw / np.mean(sp_raw)
        return sp.tolist()

    sp_z = unfolded_spacings("zeta", 400.0, "positive")
    sp_c5p = unfolded_spacings("chi_5_1", 268.0, "positive")
    sp_c5n = unfolded_spacings("chi_5_1", 268.0, "negative")
    assert abs(float(np.var(sp_z, ddof=1)) - d10["gue_spacing_stats"]["zeta_pos_200"]["variance_unit_mean"]) < 1e-10
    assert abs(float(np.var(sp_c5p, ddof=1)) - d10["gue_spacing_stats"]["chi_5_1_pos_200"]["variance_unit_mean"]) < 1e-10
    cache["m10_gue_spacings"] = {
        "zeta_pos_200": sp_z,
        "chi_5_1_pos_200": sp_c5p,
        "chi_5_1_neg_200": sp_c5n,
    }

    out_cache = OUTPUT_DIR / CACHE_PATH.name
    out_cache.write_text(json.dumps(cache, allow_nan=False) + "\n", encoding="utf-8")
    print(f"[cache] Saved recomputed arrays to {out_cache} in {time.time() - t0:.2f}s")
    return cache


# ---------------------------------------------------------------------------
# FIGURE 1: Flagship Concrete L^2 Dirac & Witten SUSY Potentials (Module 16)
# ---------------------------------------------------------------------------
def make_fig_flagship(cache: Dict[str, Any]) -> None:
    d16 = load_json("16")
    pa_c = cache["l2_part_a"]
    pb_c = cache["l2_part_b_causal"]
    pc_c = cache["l2_part_c"]
    pd = d16["part_d_semiclassical_confining"]
    true_z8 = np.array(d16["posthoc_validation"]["true_zeta_first_8"])

    fig = plt.figure(figsize=(13.2, 9.4), constrained_layout=True)
    gs = fig.add_gridspec(2, 2, wspace=0.06, hspace=0.08)

    # --- Panel (a): Two stacked sub-axes: top = w_zeta & U_zeta^+-; bottom = causal light-cone deviations ---
    gs_a = gs[0, 0].subgridspec(2, 1, height_ratios=[1.15, 0.95], hspace=0.22)
    axa_top = fig.add_subplot(gs_a[0])
    axa_bot = fig.add_subplot(gs_a[1])

    s_z = np.array(pa_c["zeta"]["s"])
    w_z = np.array(pa_c["zeta"]["w"])
    Up_z = np.array(pa_c["zeta"]["U_plus"])
    Um_z = np.array(pa_c["zeta"]["U_minus"])

    l1, = axa_top.plot(s_z, Up_z, color=PAL["navy"], lw=1.45, label=r"$U_\zeta^+(s) = w_\zeta^2 + w'_\zeta$")
    l2, = axa_top.plot(s_z, Um_z, color=PAL["teal"], lw=1.35, ls="--", label=r"$U_\zeta^-(s) = w_\zeta^2 - w'_\zeta$")
    axa_top.axhline(0.0, color="#94a3b8", lw=0.7, ls=":")
    axa_top.set_xlim(0.0, 2.30)
    axa_top.set_ylim(-31.5, 36.5)
    axa_top.set_ylabel(r"$U_\zeta^\pm(s)$")
    axa_top.set_title(r"(a) Unweighted $L^2((0,\infty),ds)$ Witten SUSY & Causal Prime Light-Cone", pad=6)
    axa_top.grid(True)

    axa_r = axa_top.twinx()
    l3, = axa_r.plot(s_z, w_z, color=PAL["vermilion"], lw=1.6, alpha=0.92, label=r"$w_\zeta(s) = v_{2,\zeta}(s)$ (right)")
    axa_r.set_ylim(-1.35, 1.35)
    axa_r.set_ylabel(r"$w_\zeta(s)$", color=PAL["vermilion"])
    axa_r.tick_params(axis="y", colors=PAL["vermilion"], direction="in")
    axa_top.legend(handles=[l1, l2, l3], loc="upper right", ncol=3, fontsize=7.0,
                   columnspacing=0.8, handlelength=1.5, borderpad=0.25)

    # Panel (a) bottom: Causal light-cone deviations |v_2^{(P)}(s) - v_2^{(148)}(s)|
    s_b = np.array(pb_c["s"])
    cut_styles = [
        ("1", PAL["vermilion"], "-", r"$P=1$ ($s_2=0.147$)"),
        ("2", PAL["orange"], "-", r"$P=2$ ($s_3=0.349$)"),
        ("3", PAL["purple"], "-", r"$P=3$ ($s_4=0.493$)"),
        ("5", PAL["sky"], "-", r"$P=5$ ($s_7=0.773$)"),
        ("13", PAL["teal"], "-", r"$P=13$ ($s_{16}=1.186$)"),
    ]
    for p_str, col, ls, lbl in cut_styles:
        rec = pb_c["cutoffs"][p_str]
        vals = np.array([np.nan if v is None else max(1e-16, v) for v in rec["abs_diff"]], dtype=float)
        # Keep only up to slightly before PD breakdown or valid region
        mask = ~np.isnan(vals)
        axa_bot.semilogy(s_b[mask], vals[mask], color=col, ls=ls, lw=1.45, label=lbl)
        sh = rec["s_horizon"]
        axa_bot.axvline(sh, color=col, ls=":", lw=0.9, alpha=0.75)

    axa_bot.axhline(1e-14, color=PAL["slate"], ls="--", lw=0.85)
    axa_bot.text(1.42, 2.5e-14, r"Machine floor ($10^{-14}$)", fontsize=6.9, color=PAL["slate"], ha="right", va="bottom")
    axa_bot.set_xlim(0.0, 1.45)
    axa_bot.set_ylim(3e-17, 2e2)
    axa_bot.set_xlabel(r"Optical-depth coordinate $s = \frac{1}{2} r_{\mathrm{KGL}}$")
    axa_bot.set_ylabel(r"$|v_{2,\zeta}^{(P)} - v_{2,\zeta}^{(148)}|$")
    axa_bot.legend(loc="lower right", ncol=2, fontsize=6.7, columnspacing=0.7, handlelength=1.4)
    axa_bot.grid(True, which="major")

    # --- Panel (b): Real vs Complex Parity Breaking (v_1 === 0 vs p=2 turn-on) ---
    axb = fig.add_subplot(gs[0, 1])
    s_c5 = np.array(pa_c["chi_5_1"]["s"])
    v1_c5 = np.array(pa_c["chi_5_1"]["v1"])
    s2 = pa_c["chi_5_1"]["s2_horizon"]

    axb.axvspan(0.0, s2, color=PAL["pale_green"], alpha=0.72, zorder=0)
    axb.axvline(s2, color=PAL["crimson"], ls="--", lw=1.2, zorder=3)
    axb.plot(s_z, np.array(pa_c["zeta"]["v1"]), color=PAL["navy"], lw=2.0, ls="-",
             label=r"$\zeta$ ($q=1$, real): $v_{1,\zeta}(s) \equiv 0$ (exact Witten SUSY)", zorder=4)
    axb.plot(s_c5, np.array(pa_c["chi_m4"]["v1"]), color=PAL["teal"], lw=1.6, ls="--",
             label=r"$\chi_{-4}$ ($q=4$, real): $v_{1,\chi_{-4}}(s) \equiv 0$", zorder=4)
    axb.plot(s_c5, v1_c5, color=PAL["purple"], lw=1.65,
             label=r"$\chi_5^{(1)}$ ($q=5$, complex): chiral mass $v_1(s) \neq 0$ for $s > s_2$", zorder=5)

    axb.annotate(
        rf"$p=2$ causal horizon" + "\n" + rf"$s_2 = \frac{{1}}{{2}}(\log 2 - \delta) = {s2:.6f}$",
        xy=(s2, 0.0), xytext=(0.45, -1.78),
        fontsize=7.6, fontweight="bold", color=PAL["crimson"], ha="left", va="center",
        bbox=dict(boxstyle="round,pad=0.2", fc="#fff1f2", ec="#fda4af", lw=0.7, alpha=0.94),
        arrowprops=dict(arrowstyle="-|>", color=PAL["crimson"], lw=0.9, connectionstyle="arc3,rad=-0.12"),
        zorder=7,
    )
    axb.set_xlim(0.0, 2.30)
    axb.set_ylim(-2.55, 2.45)
    axb.set_xlabel(r"Optical-depth coordinate $s$")
    axb.set_ylabel(r"Chiral Dirac mass $v_{1,\chi}(s)$")
    axb.set_title(r"(b) Real vs. Complex Parity Breaking ($p=2$ Chiral-Mass Turn-On)", pad=6)
    axb.legend(loc="upper right", fontsize=7.3)
    axb.grid(True)

    # Inset zooming near s_2 = 0.146574
    axb_ins = axb.inset_axes([0.56, 0.09, 0.41, 0.36])
    m_z2 = (s_c5 >= 0.04) & (s_c5 <= 0.36)
    axb_ins.axvspan(0.04, s2, color=PAL["pale_green"], alpha=0.7)
    axb_ins.axvline(s2, color=PAL["crimson"], ls="--", lw=1.0)
    axb_ins.axhline(0.0, color=PAL["navy"], lw=1.1, ls=":")
    axb_ins.plot(s_c5[m_z2], v1_c5[m_z2], color=PAL["purple"], lw=1.55)
    axb_ins.set_xlim(0.04, 0.36)
    axb_ins.set_ylim(-0.35, 0.45)
    axb_ins.tick_params(labelsize=6.8)
    axb_ins.set_title(r"Zoom near $s_2 = 0.1466$", fontsize=7.1, pad=2)
    axb_ins.set_facecolor("white")
    axb_ins.grid(True, alpha=0.3)

    # --- Panel (c): Soliton blow-up vs Alpoge Rallis-Theta Shield ---
    axc = fig.add_subplot(gs[1, 0])
    s_tr = np.array([r["s"] for r in pc_c["true_curve"]])
    e_tr = np.array([r["min_eig"] for r in pc_c["true_curve"]])

    axc.axhspan(0.0, 1.30, color=PAL["pale_green"], alpha=0.35, zorder=0)
    axc.axhspan(-1.35, 0.0, color=PAL["pale_red"], alpha=0.35, zorder=0)
    axc.axhline(0.0, color=PAL["crimson"], lw=1.05, ls="--", zorder=2)
    axc.axhline(1.0, color=PAL["teal"], lw=0.9, ls=":", alpha=0.75, zorder=2)
    axc.plot(s_tr, e_tr, color=PAL["teal"], lw=2.2, label=r"Unperturbed $\zeta$ finite sections", zorder=5)

    q_styles = [
        (0.15, PAL["sky"], "-", (1.8, -0.35)),
        (0.30, PAL["orange"], "-", (1.89, -0.35)),
        (0.50, PAL["vermilion"], "-", (1.28, -0.35)),
    ]
    for qrow, (_, col, ls, _) in zip(pc_c["quartet"], q_styles):
        d0 = qrow["delta0"]
        sc_val = qrow["s_c"]
        sp = np.array([p["s"] for p in qrow["points"]])
        ep = np.array([p["min_eig"] for p in qrow["points"]])
        axc.plot(sp, ep, color=col, ls=ls, lw=1.75,
                 label=rf"Off-line quartet $\delta_0={d0:.2f}$ ($s_c={sc_val:.3f}$)", zorder=4)
        axc.scatter([sc_val], [0.0], s=42, facecolor="white", edgecolor=col, lw=1.3, zorder=6)

    axc.text(0.12, 1.07, r"Positive sampled minimum eigenvalues",
             fontsize=7.4, color=PAL["teal"], fontweight="bold")
    axc.text(0.12, -1.12, r"Injected quartet produces a negative matrix eigenvalue",
             fontsize=7.3, color=PAL["crimson"], fontweight="bold")

    axc.set_xlim(0.0, 3.80)
    axc.set_ylim(-1.28, 1.25)
    axc.set_xlabel(r"Optical-depth coordinate $s$")
    axc.set_ylabel(r"$\lambda_{\min}(I + \mathcal{K}_{\zeta, 2s})$")
    axc.set_title(r"(c) Sampled Finite Sections with an Injected Quartet", pad=6)
    axc.legend(loc="lower left", bbox_to_anchor=(0.01, 0.14), fontsize=7.2)
    axc.grid(True)

    # Inset showing |U_plus(s)| blow-up at s_c(0.30) = 1.8929
    bu = pc_c["blowup_U_0p30"]
    axc_ins = axc.inset_axes([0.58, 0.45, 0.39, 0.37])
    axc_ins.set_zorder(8)
    axc_ins.semilogy(bu["left"]["s"], np.maximum(1.0, np.abs(bu["left"]["U_plus"])), color=PAL["orange"], lw=1.45)
    axc_ins.semilogy(bu["right"]["s"], np.maximum(1.0, np.abs(bu["right"]["U_plus"])), color=PAL["orange"], lw=1.45)
    axc_ins.axvline(bu["s_c"], color=PAL["crimson"], ls="--", lw=1.0)
    axc_ins.set_xlim(bu["s_c"] - 0.32, bu["s_c"] + 0.32)
    axc_ins.set_ylim(1.0, 5e5)
    axc_ins.tick_params(labelsize=6.6)
    axc_ins.set_title(rf"$|U_\zeta^+(s)|$ blow-up ($\delta_0=0.30$)", fontsize=6.9, pad=2)
    axc_ins.set_facecolor("white")
    axc_ins.grid(True, alpha=0.28)

    # --- Panel (d): Non-circular Borg-Marchenko / WKB Sturm-Liouville eigenvalue flow ---
    axd = fig.add_subplot(gs[1, 1])
    flow = pd["prime_eigenvalue_flow_q1"]
    P_labels = [str(r["P_cutoff"]) for r in flow]
    x_idx = np.arange(len(flow))
    eig_mat = np.array([r["eigenvalues"] for r in flow])  # (7, 8)
    deltas = eig_mat - true_z8[None, :]

    cmap = plt.cm.viridis(np.linspace(0.08, 0.90, 8))
    axd.axhline(0.0, color=PAL["slate"], ls="--", lw=1.15, zorder=2, label=r"Exact $\zeta$ zeros $\gamma_k^{\mathrm{true}}$")
    for k in range(8):
        axd.plot(x_idx, deltas[:, k], marker="o", markersize=4.0, color=cmap[k], lw=1.45,
                 label=rf"$k={k+1}$ ($\gamma_{k+1}={true_z8[k]:.2f}$)")

    axd.set_xticks(x_idx)
    axd.set_xticklabels([f"$P={p}$" for p in P_labels], fontsize=7.9)
    axd.set_xlim(-0.25, len(flow) - 0.65)
    axd.set_ylim(-0.78, 0.80)
    axd.set_xlabel(r"Prime-power cutoff $P$ (from $16\pi^2 e^{4s}$ smooth WKB at $P=1$ to $P=148$)")
    axd.set_ylabel(r"Eigenvalue offset $\gamma_k^{(P)} - \gamma_k^{\mathrm{true}}$")
    axd.set_title(r"(d) Eight Fitted Levels on $[0,1.35]$ ($P = 1 \to 148$)", pad=6)
    axd.legend(loc="upper right", ncol=2, fontsize=6.7, columnspacing=0.65, handlelength=1.35)
    axd.grid(True)

    # Inset: log10 mean & max error vs P
    axd_ins = axd.inset_axes([0.56, 0.09, 0.41, 0.32])
    mean_err = [r["mean_abs_err_vs_true_zeros"] for r in flow]
    max_err = [r["max_abs_err_vs_true_zeros"] for r in flow]
    axd_ins.semilogy(x_idx, max_err, marker="s", ms=3.2, color=PAL["vermilion"], lw=1.25, label="Max err")
    axd_ins.semilogy(x_idx, mean_err, marker="o", ms=3.2, color=PAL["navy"], lw=1.25, label="Mean err")
    axd_ins.set_xticks(x_idx)
    axd_ins.set_xticklabels(P_labels, fontsize=6.2)
    axd_ins.set_ylim(5e-4, 1.5)
    axd_ins.tick_params(labelsize=6.4)
    axd_ins.set_title(r"$|\gamma_k^{(P)}-\gamma_k^{\mathrm{true}}|$ decay", fontsize=6.9, pad=2)
    axd_ins.legend(loc="lower left", fontsize=6.2, handlelength=1.2)
    axd_ins.set_facecolor("white")
    axd_ins.grid(True, alpha=0.28)

    save_figure(fig, "fig_flagship_concrete_l2_dirac_potentials")


# ---------------------------------------------------------------------------
# FIGURE 2: Why RH Holds — Krein Ghost Bifurcation (Module 15)
# ---------------------------------------------------------------------------
def make_fig0_krein_ghost(cache: Dict[str, Any]) -> None:
    d15 = load_json("15")
    bif = cache["m15_bifurcation"]
    gdrop = cache["m15_ghost_drop"]
    shield = d15["experiment_2_ghost_deformation"]["rallis_theta_shield"]
    ow = d15["experiment_2_ghost_deformation"]["odd_wavepacket"]
    def_ann = d15["experiment_3_lax_phillips_defect"]["defect_annihilation"]

    fig = plt.figure(figsize=(13.2, 9.2), constrained_layout=True)
    gs = fig.add_gridspec(2, 2, wspace=0.06, hspace=0.08)

    # --- Panel (a): lambda_min(G_pert, T=7.5) crossing into negative ghost regime ---
    axa = fig.add_subplot(gs[0, 0])
    axa.axhspan(0.0, 0.85, color=PAL["pale_green"], alpha=0.35, zorder=0)
    axa.axhspan(-2.85, 0.0, color=PAL["pale_red"], alpha=0.35, zorder=0)
    axa.axhline(0.0, color=PAL["crimson"], ls="--", lw=1.05, zorder=2)

    ch_specs = [
        ("zeta", PAL["navy"], "-", r"$\zeta$ ($q=1$, $\delta_{\mathrm{sign}} = 0.005$)"),
        ("chi_m4", PAL["teal"], "-", r"$\chi_{-4}$ ($q=4$, $\delta_{\mathrm{sign}} = 0.140$)"),
        ("chi_5_1", PAL["purple"], "-", r"$\chi_5^{(1)}$ ($q=5$, $\delta_{\mathrm{sign}} = 0.185$)"),
    ]
    for cname, col, ls, lbl in ch_specs:
        tr = bif[cname]["trace"]
        d0s = np.array([r["delta0"] for r in tr])
        lmins = np.array([r["lambda_min_G"] for r in tr]) * 1e3
        axa.plot(d0s, lmins, color=col, ls=ls, lw=1.8, label=lbl, zorder=4)
        ds = bif[cname]["delta_sign_flip"]
        axa.scatter([ds], [0.0], s=36, facecolor="white", edgecolor=col, lw=1.2, zorder=6)

    axa.text(0.24, 0.69, r"$\kappa_- = 0$ ($\lambda_{\min} > 0$, Hilbert-valid)",
             fontsize=7.6, color=PAL["teal"], fontweight="bold")
    axa.text(0.015, -2.55, r"$\kappa_- = 1$ ($\lambda_{\min} < 0$, Krein Ghost Mode)",
             fontsize=7.6, color=PAL["crimson"], fontweight="bold")
    axa.set_xlim(0.0, 0.35)
    axa.set_ylim(-2.80, 0.82)
    axa.set_xlabel(r"Off-line shift $\delta_0$ ($\rho_0 = \frac{1}{2} + \delta_0 + i\gamma_0$, $T=7.5$)")
    axa.set_ylabel(r"$10^3 \cdot \lambda_{\min}(G_{\mathrm{pert}, T})$")
    axa.set_title(r"(a) Krein–Gram Positivity Breakdown ($\kappa_-: 0 \to 1$)", pad=6)
    axa.legend(loc="lower left", bbox_to_anchor=(0.01, 0.13), fontsize=7.3)
    axa.grid(True)

    # --- Panel (b): Hamiltonian-Hopf / Krein-collision trajectory in complex z-plane ---
    gs_b = gs[0, 1].subgridspec(1, 2, width_ratios=[1.25, 0.95], wspace=0.12)
    axb1 = fig.add_subplot(gs_b[0])
    axb2 = fig.add_subplot(gs_b[1], sharey=axb1)

    for cname, col in (("chi_m4", PAL["teal"]), ("chi_5_1", PAL["purple"])):
        tr = bif[cname]["trace"]
        re_pts, im_pts = [], []
        c_re_p, c_im_p, c_re_m, c_im_m = [], [], [], []
        for r in tr:
            for rv in r["real_window"]:
                if 7.8 <= rv <= 13.5:
                    re_pts.append(rv)
                    im_pts.append(0.0)
            if r["complex_pairs"]:
                rp, ip = r["complex_pairs"][0]
                rm, im_ = r["complex_pairs"][1]
                c_re_p.append(rp)
                c_im_p.append(ip)
                c_re_m.append(rm)
                c_im_m.append(im_)
        axb1.scatter(re_pts, im_pts, s=7, color=col, alpha=0.45, zorder=3)
        lbl_char = r"\chi_{-4}" if cname == "chi_m4" else r"\chi_5^{(1)}"
        axb1.plot(c_re_p, c_im_p, color=col, lw=2.0, zorder=5,
                  label=rf"${lbl_char}$ ($\delta_{{\mathrm{{HH}}}}={bif[cname]['delta_hh']:.3f}$)")
        axb1.plot(c_re_m, c_im_m, color=col, lw=2.0, zorder=5)
        axb1.scatter([c_re_p[0]], [0.0], s=44, marker="*", facecolor="white", edgecolor=col, lw=1.0, zorder=7)
        axb1.scatter([c_re_p[-1], c_re_m[-1]], [c_im_p[-1], c_im_m[-1]], s=24, color=col, zorder=7)

    axb1.axhline(0.0, color=PAL["slate"], lw=0.85, ls=":")
    axb1.annotate(r"$\chi_{-4}$ collision", xy=(9.89, 0.01), xytext=(8.65, 0.16),
                  fontsize=7.2, color=PAL["teal"], fontweight="bold",
                  arrowprops=dict(arrowstyle="-|>", color=PAL["teal"], lw=0.8))
    axb1.annotate(r"$\chi_5^{(1)}$ collision", xy=(10.31, -0.01), xytext=(10.75, -0.17),
                  fontsize=7.2, color=PAL["purple"], fontweight="bold",
                  arrowprops=dict(arrowstyle="-|>", color=PAL["purple"], lw=0.8))
    axb1.set_xlim(8.3, 12.8)
    axb1.set_ylim(-0.38, 0.38)
    axb1.set_xlabel(r"$\mathrm{Re}(z)$ ($\chi_{-4}, \chi_5^{(1)}$)")
    axb1.set_ylabel(r"$\mathrm{Im}(z)$")
    axb1.legend(loc="upper left", fontsize=6.9)
    axb1.grid(True)

    # Right sub-panel: zeta around gamma_0 = 17.5
    tr_z = bif["zeta"]["trace"]
    cz_rp = [r["complex_pairs"][0][0] for r in tr_z if r["complex_pairs"]]
    cz_ip = [r["complex_pairs"][0][1] for r in tr_z if r["complex_pairs"]]
    cz_rm = [r["complex_pairs"][1][0] for r in tr_z if r["complex_pairs"]]
    cz_im = [r["complex_pairs"][1][1] for r in tr_z if r["complex_pairs"]]
    axb2.axhline(0.0, color=PAL["slate"], lw=0.85, ls=":")
    axb2.plot(cz_rp, cz_ip, color=PAL["navy"], lw=2.1, label=r"$\zeta$ ($\delta_{\mathrm{HH}}=0.005$)")
    axb2.plot(cz_rm, cz_im, color=PAL["navy"], lw=2.1)
    axb2.scatter([17.5], [0.0], s=48, marker="*", facecolor="white", edgecolor=PAL["navy"], lw=1.0, zorder=7)
    axb2.scatter([cz_rp[-1], cz_rm[-1]], [cz_ip[-1], cz_im[-1]], s=24, color=PAL["navy"], zorder=7)
    axb2.text(17.56, 0.25, r"$\gamma_0 \pm i\delta_0$" + "\n" + r"($17.5 \pm 0.35i$)",
              fontsize=7.3, color=PAL["navy"], fontweight="bold", ha="left")
    axb2.set_xlim(16.9, 18.25)
    axb2.set_xlabel(r"$\mathrm{Re}(z)$ ($\zeta$)")
    axb2.tick_params(labelleft=False)
    axb2.legend(loc="lower right", fontsize=6.9)
    axb2.grid(True)
    axb1.set_title(r"(b) Krein-Collision: $\chi_{-4}, \chi_5^{(1)}$", fontsize=9.6, pad=6)
    axb2.set_title(r"$\zeta$ ($\gamma_0 = 17.5$)", fontsize=9.6, pad=6)

    # --- Panel (c): Ghost blow-up vs Rallis-Theta Hilbert ceiling ---
    axc = fig.add_subplot(gs[1, 0])
    Ts = np.array(gdrop["T"])
    d0_cols = [
        ("0.35", PAL["vermilion"], r"$\delta_0 = 0.35$"),
        ("0.2", PAL["orange"], r"$\delta_0 = 0.20$"),
        ("0.1", PAL["purple"], r"$\delta_0 = 0.10$"),
        ("0.05", PAL["sky"], r"$\delta_0 = 0.05$"),
        ("0.02", PAL["navy"], r"$\delta_0 = 0.02$"),
    ]
    for d0_s, col, lbl in d0_cols:
        arr_y = np.array([np.nan if v is None else float(v) for v in gdrop["curves"][d0_s]], dtype=float)
        mask_fin = np.isfinite(arr_y)
        axc.loglog(Ts[mask_fin], arr_y[mask_fin], color=col, lw=1.65, label=lbl)

    # Overlay exact JSON T_sweep arithmetic points for delta_0 = 0.20 (zeta)
    t_sw = [r["T"] for r in ow["zeta"]["T_sweep_delta0_0p20"]]
    h_sw = [abs(r["h_pert"]) for r in ow["zeta"]["T_sweep_delta0_0p20"]]
    axc.scatter(t_sw, h_sw, s=26, facecolor="white", edgecolor=PAL["orange"], lw=1.1, zorder=6,
                label=r"Computed $|[h_T,h_T]_{\mathrm{pert}}|$ ($T\leq 10$)")

    # Rallis-Theta Hilbert ceilings C_chi * exp(eps * T), eps = 0.01
    for cname, tag, style in (("zeta", r"\zeta", "--"), ("chi_5_1", r"\chi_5^{(1)}", ":")):
        params = shield[cname]
        ceiling = params["C_chi"] * np.exp(params["eps"] * Ts)
        axc.loglog(Ts, ceiling, color=PAL["teal"], ls=style, lw=1.8,
                   label=rf"Assumed $C_{{{tag}}}e^{{{params['eps']}T}}$")

    # Mark exact T_shield intersections from JSON
    for sc_row in shield["zeta"]["scales"]:
        Ts_val = sc_row["T_shield"]
        c_val = shield["zeta"]["C_chi"] * math.exp(shield["zeta"]["eps"] * Ts_val)
        axc.scatter([Ts_val], [c_val], s=44, marker="*", facecolor=PAL["teal"], edgecolor="white", lw=0.5, zorder=7)
    axc.annotate(r"$T_{\mathrm{shield}}(0.35)=42.0$", xy=(42.04, math.exp(0.4204)), xytext=(8.5, 4e3),
                 fontsize=7.2, color=PAL["teal"], fontweight="bold",
                 arrowprops=dict(arrowstyle="-|>", color=PAL["teal"], lw=0.8))
    axc.annotate(r"$T_{\mathrm{shield}}(0.02)=2278$", xy=(2277.5, math.exp(22.775)), xytext=(18.0, 1.5e11),
                 fontsize=7.2, color=PAL["teal"], fontweight="bold", ha="left",
                 arrowprops=dict(arrowstyle="-|>", color=PAL["teal"], lw=0.8))

    axc.set_xlim(3.8, 3200.0)
    axc.set_ylim(1e-7, 1e15)
    axc.set_xlabel(r"Cutoff scale $T$")
    axc.set_ylabel(r"Ghost norm deficit $2I(T\delta_0)^2$ / Ceiling")
    axc.set_title(r"(c) Ghost Deficit and Assumed Exponential Bound", pad=6)
    axc.legend(loc="lower right", ncol=2, fontsize=6.7, columnspacing=0.6, handlelength=1.4)
    axc.grid(True, which="major")

    # --- Panel (d): Lax-Phillips Defect Annihilation in L^2((0, infty), dx) ---
    axd = fig.add_subplot(gs[1, 1])
    lp_specs = [
        ("zeta", "d0_0.15", PAL["navy"], "-", "o", r"$\zeta$, $\delta_0=0.15$"),
        ("zeta", "d0_0.30", PAL["navy"], "--", "s", r"$\zeta$, $\delta_0=0.30$"),
        ("zeta", "d0_0.45", PAL["navy"], ":", "^", r"$\zeta$, $\delta_0=0.45$"),
        ("chi_m4", "d0_0.15", PAL["teal"], "-", "o", r"$\chi_{-4}$, $\delta_0=0.15$"),
        ("chi_m4", "d0_0.45", PAL["teal"], ":", "^", r"$\chi_{-4}$, $\delta_0=0.45$"),
        ("chi_5_1", "d0_0.15", PAL["purple"], "-", "o", r"$\chi_5^{(1)}$, $\delta_0=0.15$"),
        ("chi_5_1", "d0_0.45", PAL["purple"], ":", "^", r"$\chi_5^{(1)}$, $\delta_0=0.45$"),
    ]
    for cname, d0k, col, ls, mk, lbl in lp_specs:
        rows = def_ann[cname]["by_gamma0"]["gamma0_2.0"][d0k]
        Ms = [r["M"] for r in rows]
        defs = [r["defect_ratio"] for r in rows]
        axd.semilogx(Ms, defs, base=2, color=col, ls=ls, marker=mk, ms=4.5, lw=1.6, label=lbl)

    axd.set_xticks([4, 8, 16, 32, 64])
    axd.set_xticklabels(["4", "8", "16", "32", "64"])
    axd.xaxis.set_minor_locator(plt.NullLocator())
    axd.set_xlim(3.5, 72)
    axd.set_ylim(0.0, 1.02)
    axd.set_xlabel(r"Backward-shift dimension $M$ ($t_k = k\,\Delta t$, $\Delta t=0.08$, $\gamma_0=2.0$)")
    axd.set_ylabel(r"Normalized defect $\|P_{\mathcal{K}_{\chi,M}^{\mathrm{NB}}}\eta_{\rho_0}\|_{L^2} / \|\eta_{\rho_0}\|_{L^2}$")
    axd.set_title(r"(d) $L^2((0,\infty),dx)$ Lax–Phillips Defect Decay ($M = 4 \to 64$)", pad=6)
    axd.legend(loc="lower left", ncol=2, fontsize=6.9, columnspacing=0.7, handlelength=1.6)
    axd.grid(True)

    save_figure(fig, "fig0_why_rh_holds_krein_ghost_bifurcation")


# ---------------------------------------------------------------------------
# FIGURE 3: Alpoge-to-HP Positivity Transfer Functor (Modules 01 & 02)
# ---------------------------------------------------------------------------
def make_fig1_alpoge_functor(cache: Dict[str, Any]) -> None:
    d01 = load_json("01")
    d02 = load_json("02")
    th_chars = d02["theta_gram_chain"]["characters"]
    r_dense = cache["m01_riesz_dense"]
    l_dense = cache["m01_landau_dense"]

    fig, axes = plt.subplots(1, 3, figsize=(14.8, 4.7), constrained_layout=True)

    # --- Panel (a): 24-step Rallis-Petersson Gram positivity & Bost slope vs D_arith(m) ---
    axa = axes[0]
    c_styles = [
        ("zeta", PAL["navy"], "-", r"$\zeta$ ($q=1$)"),
        ("chi_m3", PAL["magenta"], "--", r"$\chi_{-3}$ ($q=3$)"),
        ("chi_m4", PAL["teal"], "-", r"$\chi_{-4}$ ($q=4$)"),
        ("chi_5_real", PAL["sky"], "--", r"$\chi_5^{\mathrm{real}}$ ($q=5$)"),
        ("chi_5_1", PAL["purple"], "-", r"$\chi_5^{(1)}$ ($q=5$)"),
        ("chi_7_1", PAL["orange"], "-", r"$\chi_7^{(1)}$ ($q=7$)"),
    ]
    for cname, col, ls, lbl in c_styles:
        steps = th_chars[cname]["steps"]
        d_arith = [s["arith_divisibility_slope_gain"] for s in steps]
        lmin_l10 = [s["log10_lambda_min"] for s in steps]
        axa.plot(d_arith, lmin_l10, color=col, ls=ls, marker=".", ms=4.5, lw=1.6, label=lbl)

    axa.set_xlabel(r"Cumulative arithmetic divisibility gain $D_{\mathrm{arith}}(m)$")
    axa.set_ylabel(r"$\log_{10}\lambda_{\min}(\mathcal{G}_m)$ (strictly $> -\infty$, $\mathcal{G}_m \succ 0$)")
    axa.set_title(r"(a) Finite Lattice Model, 24 Gram Matrices", pad=6)
    axa.legend(loc="lower left", ncol=2, fontsize=6.8, columnspacing=0.65, handlelength=1.4)
    axa.grid(True)

    # Inset: Bost slope per step vs m = 1..24
    axa_ins = axa.inset_axes([0.52, 0.56, 0.45, 0.36])
    axa_ins.set_zorder(8)
    for cname, col, ls, _ in c_styles:
        steps = th_chars[cname]["steps"]
        ms = [s["m"] for s in steps]
        bs = [s["bost_slope_per_step"] for s in steps]
        axa_ins.plot(ms, bs, color=col, ls=ls, lw=1.2)
    axa_ins.set_xlim(1, 24)
    axa_ins.set_ylim(0.73, 0.83)
    axa_ins.set_xlabel(r"Step $m$", fontsize=6.5, labelpad=1)
    axa_ins.set_title(r"Bost slope / step", fontsize=6.9, pad=2)
    axa_ins.tick_params(labelsize=6.2)
    axa_ins.set_facecolor("white")
    axa_ins.grid(True, alpha=0.28)

    # --- Panel (b): Normalized Riesz-ramp errors vs Inequality (M) ceiling ---
    axb = axes[1]
    xs = np.array(r_dense["x"])
    axb.axhline(1.0, color=PAL["crimson"], ls="--", lw=1.6, label=r"Chosen envelope ($C_0=1$)", zorder=5)
    axb.axhspan(1.0, 2.2, color=PAL["pale_red"], alpha=0.45, zorder=0)

    r_specs = [
        ("zeta", "k_1", PAL["navy"], "-", r"$\zeta$ ($k=1$)"),
        ("zeta", "k_2", PAL["sky"], "-", r"$\zeta$ ($k=2$)"),
        ("chi_m4", "k_1", PAL["teal"], "--", r"$\chi_{-4}$ ($k=1$)"),
        ("chi_m4", "k_2", PAL["teal"], "-", r"$\chi_{-4}$ ($k=2$)"),
        ("chi_5_1", "k_1", PAL["purple"], "--", r"$\chi_5^{(1)}$ ($k=1$)"),
        ("chi_5_1", "k_2", PAL["purple"], "-", r"$\chi_5^{(1)}$ ($k=2$)"),
    ]
    for cname, kstr, col, ls, lbl in r_specs:
        axb.loglog(xs, r_dense["ratios"][cname][kstr], color=col, ls=ls, lw=1.35, alpha=0.88, label=lbl)

    # Overlay exact JSON window maxima from 01_alpoge_grh_architecture
    emp = d01["empirical_riesz_verification"]["characters"]
    for cname, kstr, col in (("zeta", "k_1", PAL["navy"]), ("chi_m4", "k_2", PAL["teal"]), ("chi_5_1", "k_2", PAL["purple"])):
        ws = emp[cname]["orders"][kstr]["windows"]
        axb.scatter([w["Y_lo"] for w in ws], [w["max_ratio_to_envelope"] for w in ws],
                    s=18, facecolor="white", edgecolor=col, lw=0.9, zorder=6)

    axb.text(8e4, 1.18, r"Above chosen envelope", fontsize=7.2, color=PAL["crimson"], fontweight="bold", ha="right")
    axb.set_xlim(3.8, 1.2e5)
    axb.set_ylim(1e-5, 2.2)
    axb.set_xlabel(r"Scale $x$ ($[Y, Y^{3/2}]$ windows up to $10^5$)")
    axb.set_ylabel(r"$|E_k(x,\chi)| / (C_\chi x^{1/2}\log^2 x)$")
    axb.set_title(r"(b) Empirical Riesz-Ramp Errors vs. Inequality (M)", pad=6)
    axb.legend(loc="lower left", ncol=2, fontsize=6.7, columnspacing=0.65, handlelength=1.45)
    axb.grid(True, which="major")

    # --- Panel (c): Quantitative Gamma-localized Landau threshold log10 Y_* ---
    axc = axes[2]
    betas = np.array(l_dense["betas"])
    g_styles = [
        ("200.0", PAL["vermilion"], r"$\gamma_0 = 200$"),
        ("50.0", PAL["orange"], r"$\gamma_0 = 50$"),
        ("14.1347", PAL["teal"], r"$\gamma_0 = 14.135$"),
        ("0.0", PAL["navy"], r"$\gamma_0 = 0$"),
    ]
    for g0s, col, lbl in g_styles:
        axc.plot(betas, l_dense["curves"]["zeta"][g0s], color=col, ls="-", lw=1.7, label=rf"$\zeta$, {lbl}")
        axc.plot(betas, l_dense["curves"]["chi_5_1"][g0s], color=col, ls="--", lw=1.35, alpha=0.88)

    # Overlay exact JSON grid points for zeta and chi_5_1
    for cname, mk in (("zeta", "o"), ("chi_5_1", "s")):
        for row in d01["landau_dichotomy"]["k_2"][cname]["grid"]:
            if row["gamma0"] in (0.0, 200.0):
                axc.scatter([row["beta0"]], [row["log10_Y_star"]], s=14, marker=mk,
                            facecolor="white", edgecolor=PAL["navy"] if row["gamma0"] == 0.0 else PAL["vermilion"], lw=0.75, zorder=6)

    axc.axvline(0.5, color=PAL["slate"], ls=":", lw=1.0)
    axc.set_xlim(0.50, 1.00)
    axc.set_ylim(0.0, 540.0)
    axc.set_xlabel(r"Hypothetical off-line real part $\beta_0 \in (0.5, 1.0)$")
    axc.set_ylabel(r"Threshold $\log_{10} Y_*(\beta_0, \gamma_0; q)$")
    axc.set_title(r"(c) Quantitative Landau Threshold (Solid: $\zeta$; Dashed: $\chi_5^{(1)}$)", pad=6)
    axc.legend(loc="upper right", fontsize=6.9)
    axc.grid(True)

    # Inset zooming beta0 in [0.68, 0.99]
    axc_ins = axc.inset_axes([0.36, 0.36, 0.60, 0.42])
    m_b = betas >= 0.68
    for g0s, col, _ in g_styles:
        axc_ins.plot(betas[m_b], np.array(l_dense["curves"]["zeta"][g0s])[m_b], color=col, ls="-", lw=1.35)
        axc_ins.plot(betas[m_b], np.array(l_dense["curves"]["chi_5_1"][g0s])[m_b], color=col, ls="--", lw=1.1)
    axc_ins.set_xlim(0.68, 1.00)
    axc_ins.set_ylim(4.0, 52.0)
    axc_ins.tick_params(labelsize=6.4)
    axc_ins.set_title(r"$\beta_0 \geq 0.70$ zoom", fontsize=6.9, pad=2)
    axc_ins.set_facecolor("white")
    axc_ins.grid(True, alpha=0.28)

    save_figure(fig, "fig1_alpoge_to_hp_functor")


# ---------------------------------------------------------------------------
# FIGURE 4: Prime-Only Rayleigh-Ritz Spectra (Module 09)
# ---------------------------------------------------------------------------
def make_fig2_prime_spectra() -> None:
    d09 = load_json("09")
    chars = d09["characters"]
    T_keys = ["4.0", "5.5", "7.0", "8.5"]
    T_vals = [4.0, 5.5, 7.0, 8.5]

    fig, axes = plt.subplots(1, 3, figsize=(14.8, 4.9), constrained_layout=True)

    def plot_char_panel(ax: plt.Axes, cname: str, title: str, n_show: int = 4) -> None:
        ch = chars[cname]
        ref_p = ch["reference_first_5_pos"][:n_show]
        ref_n = ch["reference_first_5_neg_desc"][:n_show]
        for gp in ref_p:
            ax.axhline(gp, color=PAL["slate"], ls="--", lw=0.8, alpha=0.65, zorder=1)
        for gn in ref_n:
            ax.axhline(gn, color=PAL["slate"], ls="--", lw=0.8, alpha=0.65, zorder=1)
        ax.axhline(0.0, color="#94a3b8", lw=0.75, ls=":", zorder=1)

        col_p = PAL["navy"] if cname == "zeta" else PAL["teal"]
        col_n = PAL["vermilion"] if cname == "zeta" else PAL["orange"]
        for ti, tk in enumerate(T_keys):
            tr = ch["trajectories"][tk]
            cp = tr["certified_positive"][:n_show]
            cn = tr["certified_negative_desc"][:n_show]
            ax.errorbar(
                [T_vals[ti]] * len(cp),
                [x["eigenvalue"] for x in cp],
                yerr=[x["kb_residual"] for x in cp],
                fmt="o", color=col_p, ecolor=col_p, elinewidth=1.2, capsize=3.5, ms=4.5,
                label=r"Ritz value $\lambda_j^+ > 0$" if ti == 0 else None, zorder=4,
            )
            ax.errorbar(
                [T_vals[ti]] * len(cn),
                [x["eigenvalue"] for x in cn],
                yerr=[x["kb_residual"] for x in cn],
                fmt="s", color=col_n, ecolor=col_n, elinewidth=1.2, capsize=3.5, ms=4.2,
                label=r"Ritz value $\lambda_j^- < 0$" if ti == 0 else None, zorder=4,
            )

        ax.set_xticks(T_vals)
        ax.set_xticklabels([f"$4.0$\n($54$)", f"$5.5$\n($244$)", f"$7.0$\n($1096$)", f"$8.5$\n($4914$)"], fontsize=7.6)
        ax.set_xlim(3.55, 8.95)
        ax.set_xlabel(r"Prime cutoff $T$ ($\lfloor e^T \rfloor$)")
        ax.set_ylabel(r"Eigenvalue $\lambda_j(T)$ ($\pm r_{\mathrm{KB}}$)")
        ax.set_title(title, pad=6)
        ax.grid(True)

    plot_char_panel(axes[0], "zeta", r"(a) $\zeta(s)$ ($q=1$, symmetric $\pm\gamma_j$)", n_show=4)
    axes[0].set_ylim(-36.0, 41.5)
    axes[0].legend(loc="upper left", fontsize=7.3)

    # Error convergence inset inside (a)
    axa_ins = axes[0].inset_axes([0.14, 0.37, 0.72, 0.25])
    for cname, col, lbl in (("zeta", PAL["navy"], r"$\zeta$"), ("chi_m4", PAL["teal"], r"$\chi_{-4}$"), ("chi_5_1", PAL["purple"], r"$\chi_5^{(1)}$")):
        raw_errors = [chars[cname]["trajectories"][tk]["posthoc_validation"]["lowest_pos_abs_err"] for tk in T_keys]
        errs = [np.nan if err is None else max(1e-15, err) for err in raw_errors]
        axa_ins.semilogy(T_vals, errs, marker="o", ms=3.2, color=col, lw=1.2, label=lbl)
    axa_ins.set_xticks(T_vals)
    axa_ins.set_ylim(3e-16, 5e-6)
    axa_ins.tick_params(labelsize=6.3)
    axa_ins.set_title(r"$|\lambda_1^+(T)-\gamma_1|$ (display floor $10^{-15}$)", fontsize=6.9, pad=1.5)
    axa_ins.legend(loc="lower left", ncol=3, fontsize=6.0, columnspacing=0.5, handlelength=1.1)
    axa_ins.set_facecolor("white")
    axa_ins.grid(True, alpha=0.25)

    plot_char_panel(axes[1], "chi_m4", r"(b) $\chi_{-4}$ ($q=4$, symmetric $\pm\gamma_j$)", n_show=4)
    axes[1].set_ylim(-19.5, 23.2)
    axes[1].legend(loc="upper left", fontsize=7.3)

    # --- Panel (c): Asymmetric complex chi_5_1 & chi_7_1 ---
    axc = axes[2]
    for cname, col_p, col_n, dx, tag in (
        ("chi_5_1", PAL["purple"], PAL["vermilion"], -0.11, r"\chi_5^{(1)}"),
        ("chi_7_1", PAL["sky"], PAL["orange"], +0.11, r"\chi_7^{(1)}"),
    ):
        ch = chars[cname]
        for gp in ch["reference_first_5_pos"][:3]:
            axc.axhline(gp, color=col_p, ls="--", lw=0.75, alpha=0.55)
        for gn in ch["reference_first_5_neg_desc"][:3]:
            axc.axhline(gn, color=col_n, ls=":", lw=0.8, alpha=0.55)
        for ti, tk in enumerate(T_keys):
            tr = ch["trajectories"][tk]
            cp = tr["certified_positive"][:3]
            cn = tr["certified_negative_desc"][:3]
            axc.errorbar(
                [T_vals[ti] + dx] * len(cp), [x["eigenvalue"] for x in cp], yerr=[x["kb_residual"] for x in cp],
                fmt="o", color=col_p, ecolor=col_p, capsize=2.8, ms=4.2,
                label=rf"${tag}$ ($\lambda^+>0$)" if ti == 0 else None, zorder=4,
            )
            axc.errorbar(
                [T_vals[ti] + dx] * len(cn), [x["eigenvalue"] for x in cn], yerr=[x["kb_residual"] for x in cn],
                fmt="^", color=col_n, ecolor=col_n, capsize=2.8, ms=4.2,
                label=rf"${tag}$ ($\lambda^-<0$)" if ti == 0 else None, zorder=4,
            )

    axc.axhline(0.0, color="#94a3b8", lw=0.75, ls=":")
    axc.annotate(r"$\chi_5^{(1)}$: $+6.184$ vs $-4.133$ ($\Delta = +2.051$)",
                 xy=(7.0, 6.18), xytext=(3.75, 1.35), fontsize=6.9, color=PAL["purple"], fontweight="bold",
                 bbox=dict(boxstyle="round,pad=0.16", fc="#faf5ff", ec="#d8b4fe", lw=0.6),
                 arrowprops=dict(arrowstyle="-|>", color=PAL["purple"], lw=0.75))
    axc.annotate(r"$\chi_7^{(1)}$: $+4.356$ vs $-6.201$ ($\Delta = -1.845$)",
                 xy=(7.1, -6.20), xytext=(3.75, -1.85), fontsize=6.9, color=PAL["orange"], fontweight="bold",
                 bbox=dict(boxstyle="round,pad=0.16", fc="#fffbeb", ec="#fcd34d", lw=0.6),
                 arrowprops=dict(arrowstyle="-|>", color=PAL["orange"], lw=0.75))
    axc.set_xticks(T_vals)
    axc.set_xticklabels([f"$4.0$\n($54$)", f"$5.5$\n($244$)", f"$7.0$\n($1096$)", f"$8.5$\n($4914$)"], fontsize=7.6)
    axc.set_xlim(3.55, 8.95)
    axc.set_ylim(-14.5, 18.2)
    axc.set_xlabel(r"Prime cutoff $T$ ($\lfloor e^T \rfloor$)")
    axc.set_ylabel(r"Asymmetric eigenvalues $\lambda_j^\pm(T)$")
    axc.set_title(r"(c) Asymmetric Complex $\chi_5^{(1)}$ & $\chi_7^{(1)}$ Branches", pad=6)
    axc.legend(loc="upper left", ncol=2, fontsize=6.6, columnspacing=0.6, handlelength=1.2)
    axc.grid(True)

    save_figure(fig, "fig2_prime_only_spectra_zeta_and_dirichlet")


# ---------------------------------------------------------------------------
# FIGURE 5: Hermite-Biehler, de Branges Phase & Suzuki Inner Function (05 & 06)
# ---------------------------------------------------------------------------
def make_fig3_hb_de_branges(cache: Dict[str, Any]) -> None:
    d05 = load_json("05")
    d06 = load_json("06")
    th_c = cache["m06_theta_curves"]

    fig, axes = plt.subplots(1, 3, figsize=(14.8, 4.7), constrained_layout=True)

    # --- Panel (a): Normalized Hermite-Biehler margin 1 - |E^#/E|^2 > 0 ---
    axa = axes[0]
    y_styles = [
        ("0.05", PAL["vermilion"], "-", r"$\chi_5^{(1)}$, $y=0.05$"),
        ("0.25", PAL["purple"], "-", r"$\chi_5^{(1)}$, $y=0.25$"),
        ("1.0", PAL["navy"], "-", r"$\chi_5^{(1)}$, $y=1.00$"),
    ]
    for yk, col, ls, lbl in y_styles:
        rows = d05["characters"]["chi_5_1"]["K_zz_grid"][yk]
        xs = [float(r["x"]) for r in rows]
        margs = [float(r["norm_hb_margin"]) for r in rows]
        axa.plot(xs, margs, color=col, ls=ls, lw=1.55, label=lbl)

    # Also overlay zeta at y=0.25 for real-character comparison
    rows_z = d05["characters"]["zeta"]["K_zz_grid"]["0.25"]
    axa.plot([float(r["x"]) for r in rows_z], [float(r["norm_hb_margin"]) for r in rows_z],
             color=PAL["teal"], ls="--", lw=1.35, label=r"$\zeta$, $y=0.25$")
    axa.axhline(0.0, color=PAL["slate"], ls=":", lw=0.9)
    axa.set_xlim(-15.0, 25.0)
    axa.set_ylim(-0.04, 1.06)
    axa.set_xlabel(r"$x = \mathrm{Re}(z)$")
    axa.set_ylabel(r"$1 - |E_\chi^\#(z) / E_\chi(z)|^2 > 0$")
    axa.set_title(r"(a) Normalized Hermite–Biehler Margin on $\mathbb{C}_+$", pad=6)
    axa.legend(loc="upper center", fontsize=6.9, framealpha=0.96)
    axa.grid(True)

    # --- Panel (b): Monotone de Branges phase phi_chi(x) & derivative phi'_chi(x) > 0 ---
    axb = axes[1]
    ph_specs = [
        ("zeta", PAL["navy"], "-", r"$\zeta$ ($q=1$)"),
        ("chi_m4", PAL["teal"], "-", r"$\chi_{-4}$ ($q=4$)"),
        ("chi_5_1", PAL["purple"], "-", r"$\chi_5^{(1)}$ ($q=5$)"),
    ]
    for cname, col, ls, lbl in ph_specs:
        pc = d05["characters"][cname]["phase_curve"]
        xs = np.array([float(r["x"]) for r in pc])
        phis = np.array([float(r["phi_float"]) for r in pc]) / math.pi
        axb.plot(xs, phis, color=col, ls=ls, lw=1.7, label=lbl)
        pz = d05["characters"][cname]["phase_crossing_zeros"]
        axb.scatter([float(z["gamma_float"]) for z in pz], [float(z["phi_over_pi"]) for z in pz],
                    s=20, facecolor="white", edgecolor=col, lw=0.9, zorder=5)

    axb.axhline(0.0, color="#94a3b8", ls=":", lw=0.8)
    axb.axvline(0.0, color="#94a3b8", ls=":", lw=0.8)
    axb.set_xlim(-15.0, 25.0)
    axb.set_ylim(-5.0, 9.2)
    axb.set_xlabel(r"$x \in \mathbb{R}$")
    axb.set_ylabel(r"de Branges phase $\varphi_\chi(x) / \pi$")
    axb.set_title(r"(b) Monotone de Branges Phase & Zero Crossings", pad=6)
    axb.legend(loc="upper left", fontsize=7.2)
    axb.grid(True)

    # Inset: strictly positive phase derivative phi'_chi(x) > 0
    axb_ins = axb.inset_axes([0.52, 0.09, 0.45, 0.36])
    for cname, col, ls, _ in ph_specs:
        pc = d05["characters"][cname]["phase_curve"]
        axb_ins.plot([float(r["x"]) for r in pc], [float(r["phi_prime_float"]) for r in pc], color=col, ls=ls, lw=1.15)
    axb_ins.axhline(0.0, color=PAL["crimson"], ls="--", lw=0.8)
    axb_ins.set_xlim(-15.0, 25.0)
    axb_ins.set_ylim(-0.2, 7.2)
    axb_ins.tick_params(labelsize=6.3)
    axb_ins.set_title(r"Phase speed $\varphi'_\chi(x) > 0$", fontsize=6.9, pad=2)
    axb_ins.set_facecolor("white")
    axb_ins.grid(True, alpha=0.28)

    # --- Panel (c): Suzuki meromorphic inner function |Theta_{chi, omega}(z)| ---
    axc = axes[2]
    xs_th = np.array(th_c["x"])
    axc.plot(xs_th, th_c["curves"]["chi_5_1"]["0.00"], color=PAL["slate"], lw=1.9,
             label=r"$\chi_5^{(1)}$, $y=0$ ($z \in \mathbb{R}$: $|\Theta|\equiv 1$)", zorder=5)
    th_styles = [
        ("0.15", PAL["vermilion"], "-", r"$\chi_5^{(1)}$, $y=0.15$ ($\mathbb{C}_+$)"),
        ("0.50", PAL["purple"], "-", r"$\chi_5^{(1)}$, $y=0.50$ ($\mathbb{C}_+$)"),
        ("1.20", PAL["sky"], "-", r"$\chi_5^{(1)}$, $y=1.20$ ($\mathbb{C}_+$)"),
    ]
    for yk, col, ls, lbl in th_styles:
        axc.plot(xs_th, th_c["curves"]["chi_5_1"][yk], color=col, ls=ls, lw=1.55, label=lbl, zorder=4)
    axc.plot(xs_th, th_c["curves"]["zeta"]["0.50"], color=PAL["teal"], ls="--", lw=1.35,
             label=r"$\zeta$, $y=0.50$ ($\mathbb{C}_+$)", zorder=3)

    # Overlay exact JSON verification points for chi_5_1 omega=0.5
    for pt in d06["characters"]["chi_5_1"]["suzuki_inner_function_Theta"]["omega_0.5"]["samples_C_plus"]:
        axc.scatter([pt["z"][0]], [pt["abs_Theta"]], s=26, facecolor="white", edgecolor=PAL["purple"], lw=1.1, zorder=6)

    axc.set_xlim(-15.0, 25.0)
    axc.set_ylim(-0.03, 1.12)
    axc.set_xlabel(r"$x = \mathrm{Re}(z)$ ($\omega = 0.5$)")
    axc.set_ylabel(r"$|\Theta_{\chi, \omega}(x + iy)| = |\xi_\chi(z-i\omega)/\xi_\chi(z+i\omega)|$")
    axc.set_title(r"(c) Sampled Suzuki Ratio (Boundary Set by Reflection)", pad=6)
    axc.legend(loc="lower right", fontsize=6.9)
    axc.grid(True)

    save_figure(fig, "fig3_hermite_biehler_and_de_branges_phase")


# ---------------------------------------------------------------------------
# FIGURE 6: Canonical Hamiltonian & Screw Kernel (Module 06)
# ---------------------------------------------------------------------------
def make_fig4_canonical_hamiltonian(cache: Dict[str, Any]) -> None:
    d06 = load_json("06")
    psi_d = cache["m06_psi_dense"]
    M_d = cache["m06_M_dense"]
    n_conv = cache["m06_kgl_n_conv"]

    fig, axes = plt.subplots(1, 3, figsize=(14.8, 4.7), constrained_layout=True)

    # --- Panel (a): Suzuki screw function Psi_chi(t) on [0, 2.5] ---
    axa = axes[0]
    t_p = np.array(psi_d["zeta"]["t"])
    axa.plot(t_p, psi_d["zeta"]["re"], color=PAL["navy"], lw=1.8, label=r"$\Psi_\zeta(t)$ (real)")
    axa.plot(t_p, psi_d["chi_m4"]["re"], color=PAL["teal"], lw=1.7, label=r"$\Psi_{\chi_{-4}}(t)$ (real)")
    axa.plot(t_p, psi_d["chi_5_1"]["re"], color=PAL["purple"], lw=1.7, label=r"$\mathrm{Re}\,\Psi_{\chi_5^{(1)}}(t)$")
    axa.plot(t_p, psi_d["chi_5_1"]["im"], color=PAL["vermilion"], ls="--", lw=1.65,
             label=r"$\mathrm{Im}\,\Psi_{\chi_5^{(1)}}(t)$ ($p=2$ at $\log 2$)")

    # Overlay JSON samples
    for cname, col, comp in (("zeta", PAL["navy"], "re"), ("chi_m4", PAL["teal"], "re"), ("chi_5_1", PAL["vermilion"], "im")):
        pts = [r for r in d06["characters"][cname]["screw_function_Psi"]["samples"] if 0.0 <= r["t"] <= 2.5]
        axa.scatter([r["t"] for r in pts], [r[comp] for r in pts], s=14, facecolor="white", edgecolor=col, lw=0.8, zorder=6)

    axa.axvline(math.log(2.0), color=PAL["vermilion"], ls=":", lw=1.0, alpha=0.8)
    axa.text(math.log(2.0) + 0.04, -0.35, r"$t=\log 2$", fontsize=7.2, color=PAL["vermilion"], fontweight="bold")
    axa.axhline(0.0, color="#94a3b8", ls=":", lw=0.8)
    axa.set_xlim(0.0, 2.5)
    axa.set_xlabel(r"Canonical time $t$")
    axa.set_ylabel(r"Arithmetic screw function $\Psi_\chi(t)$")
    axa.set_title(r"(a) Arithmetic Suzuki Screw Function $\Psi_\chi(t)$", pad=6)
    axa.legend(loc="lower left", fontsize=7.0)
    axa.grid(True)

    # --- Panel (b): Reconstructed 2x2 Canonical Hamiltonian entries ---
    axb = axes[1]
    t_m = np.array(M_d["zeta"]["t"])
    axb.plot(t_m, M_d["zeta"]["m11"], color=PAL["navy"], lw=1.65, label=r"$\zeta$: $m_{11}(t)$")
    axb.plot(t_m, M_d["zeta"]["m22"], color=PAL["navy"], ls="--", lw=1.45, alpha=0.85, label=r"$\zeta$: $m_{22}(t)$ ($m_{12}\equiv 0$)")
    axb.plot(t_m, M_d["chi_5_1"]["m11"], color=PAL["purple"], lw=1.65, label=r"$\chi_5^{(1)}$: $m_{11}(t)$")
    axb.plot(t_m, M_d["chi_5_1"]["m22"], color=PAL["purple"], ls="--", lw=1.45, alpha=0.85, label=r"$\chi_5^{(1)}$: $m_{22}(t)$")
    axb.plot(t_m, M_d["chi_5_1"]["m12"], color=PAL["vermilion"], lw=1.85, label=r"$\chi_5^{(1)}$: $m_{12}(t) \neq 0$")
    axb.axhline(0.0, color=PAL["teal"], ls=":", lw=1.1, label=r"Real $\zeta,\chi_{-4}$: $m_{12}\equiv 0$")

    axb.set_xlim(0.0, 2.5)
    axb.set_ylim(-0.32, 0.95)
    axb.set_xlabel(r"Trace-normalized time $t$ ($\mathrm{tr}\,\mathcal{M}_\chi(t) \equiv 1$)")
    axb.set_ylabel(r"Hamiltonian entries $m_{ij}(t)$")
    axb.set_title(r"(b) $2\times 2$ Canonical Hamiltonian $\mathcal{M}_\chi(t)$", pad=6)
    axb.legend(loc="upper right", ncol=2, fontsize=6.7, columnspacing=0.6, handlelength=1.4)
    axb.grid(True)

    # --- Panel (c): Strict positivity det M_chi(t) > 0 & KGL Fredholm convergence ---
    axc = axes[2]
    axc.axhspan(0.0, 0.27, color=PAL["pale_green"], alpha=0.35, zorder=0)
    axc.axhline(0.0, color=PAL["crimson"], ls="--", lw=1.1, zorder=2)
    for cname, col, lbl in (
        ("zeta", PAL["navy"], r"$\zeta$ ($\min\det = 0.2488$)"),
        ("chi_m4", PAL["teal"], r"$\chi_{-4}$ ($\min\det = 0.1845$)"),
        ("chi_5_1", PAL["purple"], r"$\chi_5^{(1)}$ ($\min\det = 0.1627$)"),
    ):
        axc.plot(t_m, M_d[cname]["det"], color=col, lw=1.7, label=lbl)
        pts = d06["characters"][cname]["kgl_reconstruction"]["M_chi_samples_on_t_0_2p5"]
        axc.scatter([r["t"] for r in pts], [r["det"] for r in pts], s=14, facecolor="white", edgecolor=col, lw=0.8, zorder=5)

    axc.set_xlim(0.0, 2.5)
    axc.set_ylim(-0.015, 0.275)
    axc.set_xlabel(r"Trace-normalized time $t$")
    axc.set_ylabel(r"$\det\mathcal{M}_\chi(t) > 0$")
    axc.set_title(r"(c) Strict Positivity $\det\mathcal{M}_\chi(t) > 0$ & KGL Residual", pad=6)
    axc.legend(loc="lower left", bbox_to_anchor=(0.01, 0.04), fontsize=7.0)
    axc.grid(True)

    # Inset: KGL Fredholm residual across checkpoints + ODE vs KGL N-convergence
    axc_ins = axc.inset_axes([0.36, 0.13, 0.61, 0.36])
    for cname, col in (("zeta", PAL["navy"]), ("chi_m4", PAL["teal"]), ("chi_5_1", PAL["purple"])):
        cps = sorted(d06["characters"][cname]["kgl_reconstruction"]["kgl_checkpoints"].values(), key=lambda r: r["r"])
        axc_ins.semilogy([c["r"] for c in cps], [c["fredholm_rel_residual"] for c in cps],
                         color=col, marker=".", ms=3.5, lw=1.1, ls="-")
        Ns = [r["N"] for r in n_conv[cname]]
        # Plot ODE vs KGL convergence on same scale? Wait: r is in [0.25, 4.6], N is 100..1600!
        # Better: keep inset strictly Fredholm residual vs r (0.25..4.6), cleanly labeled!
    axc_ins.set_xlim(0.15, 4.7)
    axc_ins.set_ylim(8e-17, 6e-16)
    axc_ins.tick_params(labelsize=6.2)
    axc_ins.set_xlabel(r"$r_{\mathrm{KGL}}$", fontsize=6.4, labelpad=1)
    axc_ins.set_title(r"KGL Fredholm rel. residual ($\sim 2\times 10^{-16}$)", fontsize=6.6, pad=1.5)
    axc_ins.set_facecolor("white")
    axc_ins.grid(True, alpha=0.28)

    save_figure(fig, "fig4_canonical_hamiltonian_and_screw_kernel")


# ---------------------------------------------------------------------------
# FIGURE 7: Fejer-Weil Multiplicity & Suzuki Simplicity (Modules 04 & 07)
# ---------------------------------------------------------------------------
def make_fig5_multiplicity_simplicity() -> None:
    d04 = load_json("04")
    d07 = load_json("07")

    f_scans = d04["prime_only_phase"]["fine_scans_m10_to_26"]
    lam_grid = np.array(f_scans["lambda_grid"])
    c5_f = f_scans["characters"]["chi_5_1"]["fejer"]
    c5_h = f_scans["characters"]["chi_5_1"]["hann"]
    syn = d04["prime_only_phase"]["synthetic_and_natural_multiplicity_tests"]

    fig, axes = plt.subplots(1, 3, figsize=(14.8, 4.8), constrained_layout=True)

    # --- Panel (a): Fejer-Weil multiplicity functional on chi_5_1 ---
    axa = axes[0]
    axa.axhline(1.0, color=PAL["slate"], ls="--", lw=1.0, alpha=0.8, label=r"Simple multiplicity $m_\chi = 1$")
    axa.axvline(0.0, color="#94a3b8", ls=":", lw=0.8)
    for Tk, col, alpha, lw in (
        ("T=4.0", PAL["orange"], 0.65, 1.25),
        ("T=6.0", PAL["sky"], 0.75, 1.35),
        ("T=8.0", PAL["teal"], 0.85, 1.45),
        ("T=10.0", PAL["navy"], 0.95, 1.55),
    ):
        axa.plot(lam_grid, c5_f[Tk], color=col, alpha=alpha, lw=lw, label=f"Fejér {Tk}")
    axa.plot(lam_grid, c5_h["T=10.0"], color=PAL["purple"], lw=1.9, label=r"Hann $T=10.0$", zorder=5)

    peaks_c5 = d04["prime_only_phase"]["prime_only_extracted_spectra"]["chi_5_1"]["peaks"]
    axa.scatter([p["lam_peak_hann"] for p in peaks_c5], [p["m_hann_T10"] for p in peaks_c5],
                s=20, facecolor="white", edgecolor=PAL["purple"], lw=0.9, zorder=6)
    axa.set_xlim(-10.0, 26.0)
    axa.set_ylim(-0.03, 1.38)
    axa.set_xlabel(r"Spectral parameter $\lambda$")
    axa.set_ylabel(r"Multiplicity functional $\mathfrak{m}_{\chi_5^{(1)}}(\lambda; T)$")
    axa.set_title(r"(a) Fejér–Weil Multiplicity Scan on Asymmetric $\chi_5^{(1)}$", pad=6)
    axa.legend(loc="upper left", ncol=2, fontsize=6.8, columnspacing=0.65, handlelength=1.4)
    axa.grid(True)

    # --- Panel (b): Synthetic & Dedekind Double-Multiplicity Recovery ---
    axb = axes[1]
    axb.axhline(1.0, color=PAL["slate"], ls=":", lw=1.0, label=r"$m=1$ ($\zeta$ zeros)")
    axb.axhline(2.0, color=PAL["crimson"], ls="--", lw=1.05, label=r"$m=2$ ($\chi_5^{\mathrm{real}}$ / $\chi_{-4}^2$)")
    axb.plot(lam_grid, f_scans["characters"]["chi_m4"]["hann"]["T=10.0"], color=PAL["muted"], ls=":", lw=1.25,
             label=r"Single $\chi_{-4}$ (Hann $T=10$)")
    axb.plot(lam_grid, syn["chi_m4_squared_scans"]["hann"]["T=10.0"], color=PAL["teal"], lw=1.65,
             label=r"Synthetic $\chi_{-4}^2$ (Hann $T=10$)")
    axb.plot(lam_grid, syn["dedekind_Qsqrt5_x_chi5_scans"]["hann"]["T=10.0"], color=PAL["vermilion"], lw=1.75,
             label=r"Dedekind $\zeta_{\mathbb{Q}(\sqrt{5})}\times\chi_5^{\mathrm{real}}$")

    # Annotate zeta m=1 vs chi_5_real m=2 peaks inside Dedekind Q(sqrt(5)) x chi_5_real
    axb.annotate(r"$\gamma_1(\zeta)=14.13$" + "\n" + r"($m=1.000$)",
                 xy=(14.135, 1.03), xytext=(14.135, 2.34), fontsize=6.7, color=PAL["vermilion"], fontweight="bold", ha="center",
                 arrowprops=dict(arrowstyle="-|>", color=PAL["vermilion"], lw=0.8))
    axb.annotate(r"$m = 2.000$", xy=(6.648, 2.02), xytext=(8.5, 2.38),
                 fontsize=6.9, color=PAL["vermilion"], fontweight="bold", ha="center",
                 arrowprops=dict(arrowstyle="-|>", color=PAL["vermilion"], lw=0.8))

    axb.set_xlim(-10.0, 26.0)
    axb.set_ylim(-0.05, 2.75)
    axb.set_xlabel(r"Spectral parameter $\lambda$")
    axb.set_ylabel(r"Multiplicity functional $\mathfrak{m}(\lambda; T=10)$")
    axb.set_title(r"(b) Double-Multiplicity Recovery ($m=2.0$ vs. $1.0$)", pad=6)
    axb.legend(loc="upper left", fontsize=6.7)
    axb.grid(True)

    # --- Panel (c): Suzuki Trace-Power Simplicity Defect & Certified Simple Radius ---
    axc = axes[2]
    ks = [1, 2, 3]
    taus = [2.5, 3.5, 4.5]
    c_styles = [
        ("zeta", PAL["navy"], r"$\zeta$ ($q=1$)"),
        ("chi_m4", PAL["teal"], r"$\chi_{-4}$ ($q=4$)"),
        ("chi_5_1", PAL["purple"], r"$\chi_5^{(1)}$ ($q=5$)"),
        ("chi_7_1", PAL["orange"], r"$\chi_7^{(1)}$ ($q=7$)"),
    ]
    tau_ls = {2.5: ":", 3.5: "--", 4.5: "-"}
    for cname, col, lbl in c_styles:
        for tv in taus:
            defs = [d07["characters"][cname]["runs_z0_0"][f"tau_{tv}"]["defects_D_tau_k"][str(k)] for k in ks]
            axc.semilogy(ks, defs, color=col, ls=tau_ls[tv], marker="o", ms=4.2, lw=1.55,
                         label=rf"{lbl}, $\tau={tv}$" if tv == 4.5 else None)
    # Add legend entries for tau line styles
    style_handles = [
        Line2D([0], [0], color=PAL["slate"], ls=":", lw=1.4, label=r"$\tau=2.5$"),
        Line2D([0], [0], color=PAL["slate"], ls="--", lw=1.4, label=r"$\tau=3.5$"),
        Line2D([0], [0], color=PAL["slate"], ls="-", lw=1.6, label=r"$\tau=4.5$"),
    ]
    char_handles = [Line2D([0], [0], color=col, lw=1.7, marker="o", ms=4.0, label=lbl) for _, col, lbl in c_styles]

    axc.set_xticks(ks)
    axc.set_xticklabels([r"$k=1$", r"$k=2$", r"$k=3$"])
    axc.set_xlim(0.85, 3.15)
    axc.set_ylim(3e-12, 0.15)
    axc.set_xlabel(r"Schatten trace-power order $k$")
    axc.set_ylabel(r"Simplicity defect $D_{\tau, k}(\chi)$")
    axc.set_title(r"(c) Finite Trace-Power Defect and Estimated Radius $W_{\mathrm{cert}}(\tau)$", pad=6)
    axc.legend(handles=char_handles + style_handles, loc="lower left", ncol=2, fontsize=6.6, columnspacing=0.6)
    axc.grid(True, which="major")

    # Inset: growing certified simple radius W_cert(tau) across tau = 2.5, 3.5, 4.5
    axc_ins = axc.inset_axes([0.53, 0.63, 0.44, 0.33])
    axc_ins.set_zorder(8)
    for cname, col, _ in c_styles:
        ws = [d07["characters"][cname]["runs_z0_0"][f"tau_{tv}"]["certified_radius_W"] for tv in taus]
        axc_ins.plot(taus, ws, color=col, marker="s", ms=3.5, lw=1.4)
    axc_ins.set_xticks(taus)
    axc_ins.set_xlim(2.30, 4.70)
    axc_ins.set_ylim(28, 79)
    axc_ins.tick_params(labelsize=6.2)
    axc_ins.set_xlabel(r"$\tau$", fontsize=6.5, labelpad=1)
    axc_ins.set_title(r"Estimated $W_{\mathrm{cert}}(\tau)$ ($|z|<W_{\mathrm{cert}}$)", fontsize=6.7, pad=2)
    axc_ins.set_facecolor("white")
    axc_ins.grid(True, alpha=0.28)

    save_figure(fig, "fig5_fejer_weil_multiplicity_and_suzuki_simplicity")


# ---------------------------------------------------------------------------
# FIGURE 8: Dedekind Abelian Spectral Splitting, Weyl & GUE (Modules 08 & 10)
# ---------------------------------------------------------------------------
def make_fig6_dedekind_weyl_gue(cache: Dict[str, Any]) -> None:
    d08 = load_json("08")
    d10 = load_json("10")
    sp08 = d08["qzeta5_spectral_splitting"]
    w46 = sp08["resolution_comparison"]["window_46_51p5"]
    w_dense = cache["m10_weyl_dense"]
    sp_data = cache["m10_gue_spacings"]

    fig = plt.figure(figsize=(15.2, 5.2), constrained_layout=True)
    gs = fig.add_gridspec(1, 3, width_ratios=[1.05, 1.0, 1.05], wspace=0.07)

    # --- Panel (a): Q(zeta_5) Artin-Dedekind Spectral Direct-Sum Splitting ---
    gs_a = gs[0].subgridspec(2, 1, height_ratios=[1.0, 1.15], hspace=0.35)
    axa_top = fig.add_subplot(gs_a[0])
    axa_bot = fig.add_subplot(gs_a[1])

    # Top: mirror pairing of chi_5_1 and conj(chi_5_1) on [-20, 20]
    p5 = [float(x) for x in sp08["first_6_pos_chi_5_1"]]
    n5 = [float(x) for x in sp08["first_6_neg_chi_5_1_desc"]]
    p5b = [float(x) for x in sp08["first_6_pos_chi_5_1_bar"]]
    n5b = [float(x) for x in sp08["first_6_neg_chi_5_1_bar_desc"]]
    z_5 = [14.13472514]
    r_5 = [6.64845334, 9.83144443, 11.95884563, 16.03382113, 17.56699429]

    axa_top.axvline(0.0, color="#94a3b8", ls=":", lw=0.8)
    for vals, yv, col, lbl in (
        (p5 + n5, 3.0, PAL["purple"], r"$\mathbf{H}_{\chi_5^{(1)}}$"),
        (p5b + n5b, 2.0, PAL["vermilion"], r"$\mathbf{H}_{\overline{\chi_5^{(1)}}}$"),
        (r_5 + [-x for x in r_5], 1.0, PAL["sky"], r"$\mathbf{H}_{\chi_5^{\mathrm{real}}}$"),
        (z_5 + [-x for x in z_5], 0.0, PAL["navy"], r"$\mathbf{H}_\zeta$"),
    ):
        axa_top.scatter(vals, [yv] * len(vals), s=28, color=col, zorder=4)
        axa_top.axhline(yv, color=col, lw=0.65, alpha=0.35, zorder=1)
    # Connect conjugate mirror pairs (-gamma of chi_5_1 to +gamma of chi_5_1_bar)
    for g_p, g_nb in zip(p5[:3], n5b[:3]):
        axa_top.plot([g_p, -g_p], [3.0, 2.0], color=PAL["muted"], ls="--", lw=0.75, alpha=0.65)
    axa_top.set_yticks([0.0, 1.0, 2.0, 3.0])
    axa_top.set_yticklabels([r"$\zeta$", r"$\chi_5^{\mathrm{real}}$", r"$\overline{\chi_5^{(1)}}$", r"$\chi_5^{(1)}$"], fontsize=7.8)
    axa_top.set_xlim(-20.5, 20.5)
    axa_top.set_ylim(-0.6, 3.6)
    axa_top.set_xlabel(r"Eigenvalue $\gamma$ (pairing $\sigma(\mathbf{H}_{\overline{\chi}}) = -\sigma(\mathbf{H}_\chi)$)")
    axa_top.set_title(r"(a) $\mathbb{Q}(\zeta_5)$ Artin–Dedekind Spectral Splitting", pad=6)
    axa_top.grid(True, axis="x")

    # Bottom: Resolution of 13 zeros in [46, 52.3] & 1.87e-4 close pair
    sec_cols = {"zeta": PAL["navy"], "chi_5_real": PAL["sky"], "chi_5_1": PAL["purple"], "chi_5_1_bar": PAL["vermilion"]}
    for item in w46["direct_sum_eigs_sorted"]:
        axa_bot.scatter([item["eig"]], [1.0], s=32, color=sec_cols[item["sector"]], zorder=5)
    for ez in w46["exact_zeros_in_window"]:
        axa_bot.axvline(ez, color=PAL["slate"], ls=":", lw=0.6, alpha=0.45, zorder=1)
    unfac = w46["unfactored_dedekind"]["thr_1e-08"]["eigs_in_window"]
    axa_bot.scatter(unfac, [0.0] * len(unfac), s=32, marker="x", color=PAL["crimson"], lw=1.4, zorder=5)
    axa_bot.set_yticks([0.0, 1.0])
    axa_bot.set_yticklabels(["Unfactored\n(6/13)", "Direct Sum\n(13/13)"], fontsize=7.3)
    axa_bot.set_xlim(46.0, 52.3)
    axa_bot.set_ylim(-0.55, 1.65)
    axa_bot.set_xlabel(r"Spectral window $\lambda \in [46, 52.3]$ ($L=3.0$, $p^r \leq 403$)")
    axa_bot.grid(True, axis="x")

    # Inset zooming the 1.87e-4 doublet at 48.4777
    axa_ins = axa_bot.inset_axes([0.33, 0.42, 0.37, 0.48])
    g_bar = 48.47765991878317
    g_chi = 48.47784664422188
    eig_bar = w46["direct_sum_sectors"]["chi_5_1_bar"]["eigs_in_window"][1]
    eig_chi = w46["direct_sum_sectors"]["chi_5_1"]["eigs_in_window"][1]
    axa_ins.axvline(g_bar, color=PAL["vermilion"], ls="--", lw=0.9)
    axa_ins.axvline(g_chi, color=PAL["purple"], ls="--", lw=0.9)
    axa_ins.scatter([eig_bar, eig_chi], [1.0, 1.0], s=34, color=[PAL["vermilion"], PAL["purple"]], zorder=6)
    axa_ins.set_xlim(48.47755, 48.47795)
    axa_ins.set_ylim(0.5, 1.5)
    axa_ins.set_yticks([])
    axa_ins.set_xticks([48.4776, 48.4779])
    axa_ins.set_xticklabels(["48.4776", "48.4779"], fontsize=6.0)
    axa_ins.set_title(r"$\Delta\gamma = 1.87\times 10^{-4}$", fontsize=6.6, pad=1.5)
    axa_ins.set_facecolor("white")

    # --- Panel (b): Semiclassical Weyl counting staircase vs asymptotic curve ---
    axb = fig.add_subplot(gs[1])
    w_styles = [
        ("chi_7_1", PAL["orange"], r"$\chi_7^{(1)}$ ($q=7$)"),
        ("chi_5_1", PAL["purple"], r"$\chi_5^{(1)}$ ($q=5$)"),
        ("chi_m4", PAL["teal"], r"$\chi_{-4}$ ($q=4$)"),
        ("zeta", PAL["navy"], r"$\zeta$ ($q=1$)"),
    ]
    for cname, col, lbl in w_styles:
        wd = w_dense[cname]
        pz = np.sort(np.array(wd["pos_zeros"]))
        t_step = np.concatenate([[0.0], pz, [100.0]])
        n_step = np.concatenate([[0], np.arange(1, len(pz) + 1), [len(pz)]])
        axb.step(t_step, n_step, where="post", color=col, lw=1.45, label=lbl)
        axb.plot(wd["T_smooth"], wd["N_smooth_plus"], color=col, ls="--", lw=1.0, alpha=0.8)

    axb.set_xlim(0.0, 100.0)
    axb.set_ylim(0.0, 64.0)
    axb.set_xlabel(r"Spectral cutoff $T$")
    axb.set_ylabel(r"Scanned zero count $N_+(T)$ (solid) vs. $\overline{N}_+$ (dashed)")
    axb.set_title(r"(b) Semiclassical Weyl Law Staircase & Remainder $S_\chi^+(T)$", pad=6)
    axb.legend(loc="upper left", ncol=2, fontsize=6.9, columnspacing=0.65, handlelength=1.4)
    axb.grid(True)

    # Inset: exact remainder S_chi(T) = N_+(T) - N_smooth(T) across T_grid
    axb_ins = axb.inset_axes([0.06, 0.49, 0.43, 0.28])
    axb_ins.set_zorder(8)
    for cname, col, _ in w_styles:
        tgrid = d10["weyl_counting"][cname]["T_grid"]
        axb_ins.plot([r["T"] for r in tgrid], [r["remainder_N_plus_minus_smooth"] for r in tgrid],
                     color=col, marker=".", ms=3.5, lw=1.15)
    axb_ins.axhline(0.0, color=PAL["slate"], ls=":", lw=0.8)
    axb_ins.set_xlim(15.0, 105.0)
    axb_ins.set_ylim(-0.78, 0.78)
    axb_ins.tick_params(labelsize=6.1)
    axb_ins.set_title(r"$N_+ - \overline{N}_+ = S_\chi^+ + O(1/T)$", fontsize=6.6, pad=2)
    axb_ins.set_facecolor("white")
    axb_ins.grid(True, alpha=0.28)

    # --- Panel (c): Stacked Regularized Fredholm Determinant & GUE Spacing Density ---
    gs_c = gs[2].subgridspec(2, 1, height_ratios=[0.95, 1.15], hspace=0.38)
    axc_top = fig.add_subplot(gs_c[0])
    axc_bot = fig.add_subplot(gs_c[1])

    # Top: log10 relative error of det_zeta vs xi_chi/xi_chi(0) across test points
    tp_labels = [r"$z_{\mathrm{in},1}$", r"$z_{\mathrm{in},2}$", r"$z_{\mathrm{out},1}$", r"$z_{\mathrm{out},2}$"]
    x_tp = np.arange(4)
    for cname, col, dx, lbl in (
        ("zeta", PAL["navy"], -0.14, r"$\zeta$ (Cauchy reg.)"),
        ("chi_m4", PAL["teal"], 0.0, r"$\chi_{-4}$ (Cauchy reg.)"),
        ("chi_5_1", PAL["purple"], +0.14, r"$\chi_5^{(1)}$ (Cauchy reg.)"),
    ):
        tps = d10["spectral_determinant"][cname]["test_points"]
        log_reg = [math.log10(max(1e-130, tp["rel_err"])) for tp in tps]
        log_raw = [math.log10(tp["raw_truncated_rel_err"]) for tp in tps]
        axc_top.scatter(x_tp + dx, log_reg, s=26, color=col, label=lbl, zorder=5)
        if cname == "chi_5_1":
            axc_top.plot(x_tp, log_raw, color=PAL["vermilion"], marker="x", ms=5, lw=1.25, ls="--",
                         label=r"Raw Hadamard ($T\leq 100$)", zorder=4)
            log_noB = [math.log10(tp["no_B_chi_truncated_rel_err"]) for tp in tps]
            axc_top.plot(x_tp, log_noB, color=PAL["orange"], marker="^", ms=4, lw=1.1, ls=":",
                         label=r"Missing $B_\chi$ ($\chi_5^{(1)}$)", zorder=4)

    axc_top.set_xticks(x_tp)
    axc_top.set_xticklabels(tp_labels, fontsize=7.6)
    axc_top.set_xlim(-0.45, 3.45)
    axc_top.set_ylim(-120, 15)
    axc_top.set_ylabel(r"$\log_{10}\mathrm{rel.err}$")
    axc_top.set_title(r"(c) Cauchy Reconstruction of $\xi_\chi(z)/\xi_\chi(0)$ and Zero Spacings", pad=6)
    axc_top.legend(loc="lower right", ncol=2, fontsize=6.1, columnspacing=0.5, handlelength=1.2)
    axc_top.grid(True)

    # Bottom: Unfolded nearest-neighbor spacing density vs GUE, GOE, Poisson
    s_grid = np.linspace(0.0, 2.35, 300)
    p_gue = (32.0 / (math.pi ** 2)) * (s_grid ** 2) * np.exp(-4.0 * (s_grid ** 2) / math.pi)
    p_goe = (math.pi / 2.0) * s_grid * np.exp(-math.pi * (s_grid ** 2) / 4.0)
    p_poi = np.exp(-s_grid)

    bins = np.linspace(0.0, 2.2, 16)
    for key, tag, style in (
        ("zeta_pos_200", r"\zeta", {"color": PAL["pale_blue"], "edgecolor": PAL["navy"], "alpha": 0.72}),
        ("chi_5_1_pos_200", r"\chi_5^{(1)+}", {"histtype": "step", "edgecolor": PAL["purple"], "lw": 1.45}),
    ):
        spacings = np.asarray(sp_data[key])
        stats = d10["gue_spacing_stats"][key]
        if len(spacings) != stats["num_spacings"]:
            raise ValueError(f"Spacing count disagrees with module 10 for {key}")
        # Normalize by the full sample, including spacings beyond the plotted range.
        weights = np.full(len(spacings), 1.0 / (len(spacings) * (bins[1] - bins[0])))
        axc_bot.hist(spacings, bins=bins, weights=weights, **style,
                     label=rf"${tag}$ ({len(spacings)} spacings)")
    axc_bot.plot(s_grid, p_gue, color=PAL["crimson"], lw=1.85, label="GUE Wigner surmise")
    axc_bot.plot(s_grid, p_goe, color=PAL["teal"], ls="--", lw=1.35, label="GOE Wigner surmise")
    axc_bot.plot(s_grid, p_poi, color=PAL["slate"], ls=":", lw=1.35, label="Poisson ($e^{-s}$)")

    axc_bot.set_xlim(0.0, 2.25)
    axc_bot.set_ylim(0.0, 1.32)
    axc_bot.set_xlabel(r"Unfolded spacing $s_n$")
    axc_bot.set_ylabel(r"Probability density $p(s)$")
    axc_bot.legend(loc="upper right", fontsize=6.4, handlelength=1.4)
    axc_bot.grid(True)

    save_figure(fig, "fig6_dedekind_abelian_spectral_splitting")


# ---------------------------------------------------------------------------
# Main Driver
# ---------------------------------------------------------------------------
def main() -> None:
    parser = argparse.ArgumentParser(description="Generate all 8 publication figures in 13_figures/.")
    global OUTPUT_DIR
    parser.add_argument("--output-dir", type=Path, default=FIG_DIR / "rendered",
                        help="Destination for new figures and their input manifest")
    parser.add_argument("--recompute", action="store_true", help="Force recompute dense curve cache.")
    args = parser.parse_args()

    OUTPUT_DIR = args.output_dir.resolve()
    if OUTPUT_DIR == FIG_DIR:
        parser.error("Choose a separate output directory to preserve the released figures")
    if args.recompute and not __debug__:
        parser.error("Regeneration uses numerical comparisons implemented with assert; run without -O")
    OUTPUT_DIR.mkdir(parents=True, exist_ok=True)
    setup_pub_style()
    cache = build_or_load_cache(force_recompute=args.recompute)

    make_fig_flagship(cache)
    make_fig0_krein_ghost(cache)
    make_fig1_alpoge_functor(cache)
    make_fig2_prime_spectra()
    make_fig3_hb_de_branges(cache)
    make_fig4_canonical_hamiltonian(cache)
    make_fig5_multiplicity_simplicity()
    make_fig6_dedekind_weyl_gue(cache)

    # Record the bytes supplied to this rendering, independently of earlier runs.
    data_keys = ("01", "02", "04", "05", "06", "07", "08", "09", "10", "15", "16")
    inputs = [JSON_PATHS[key] for key in data_keys] + [Path(__file__).resolve()]
    if args.recompute:
        inputs.extend(ROOT_DIR / path for path in (
            "00_shared_spec/conventions.py",
            "01_alpoge_grh_architecture/alpoge_landau_bridge.py",
            "06_canonical_dirac_hamiltonians/canonical_hamiltonian_kgl.py",
            "10_berry_keating_semiclassical_gue/semiclassical_weyl_det.py",
            "15_explanatory_krein_ghost_operator/krein_ghost_hp_operator.py",
            "16_concrete_l2_dirac_schrodinger/concrete_l2_hamiltonians.py",
        ))
    cache_used = OUTPUT_DIR / CACHE_PATH.name if args.recompute else CACHE_PATH
    packages = ["numpy", "scipy", "matplotlib"]
    if args.recompute:
        packages.extend(["mpmath", "sympy"])
    stems = (
        "fig_flagship_concrete_l2_dirac_potentials", "fig0_why_rh_holds_krein_ghost_bifurcation",
        "fig1_alpoge_to_hp_functor", "fig2_prime_only_spectra_zeta_and_dirichlet",
        "fig3_hermite_biehler_and_de_branges_phase", "fig4_canonical_hamiltonian_and_screw_kernel",
        "fig5_fejer_weil_multiplicity_and_suzuki_simplicity", "fig6_dedekind_abelian_spectral_splitting",
    )
    outputs = [OUTPUT_DIR / f"{stem}.{ext}" for stem in stems for ext in ("pdf", "png")]
    manifest = {
        "output_sha256": {p.name: hashlib.sha256(p.read_bytes()).hexdigest() for p in outputs},
        "cache_mode": "recomputed" if args.recompute else "released",
        "cache_sha256": hashlib.sha256(cache_used.read_bytes()).hexdigest(),
        "input_sha256": {str(p.relative_to(ROOT_DIR)): hashlib.sha256(p.read_bytes()).hexdigest() for p in inputs},
        "python": sys.version,
        "packages": {name: version(name) for name in packages},
    }
    (OUTPUT_DIR / "figure_inputs.json").write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")
    print(f"Rendered eight figures in {OUTPUT_DIR}")


if __name__ == "__main__":
    main()
