#!/usr/bin/env python3
"""
12_computer_certificates/cert_02_hermite_biehler.py

50+ Digit Interval Certificate 02: Hermite-Biehler Positivity, Reproducing
Kernel K_chi(z, z) > 0, Reality Identity, and de Branges Phase Monotonicity.

At mpmath.iv.dps = 65 across all 5 primary primitive Dirichlet characters
(zeta, chi_m3, chi_m4, chi_5_1, chi_7_1), rigorously certifies:
  1. Reality identity: Im(xi_chi(x)) encloses 0 (as well as Im(xi'_chi(x)),
     Im(xi''_chi(x))) on the real test grid x in [-10, 15], and Schwarz
     reflection conj(xi_chi(conj(z))) = xi_chi(z), conj(E_chi(conj(z))) = E_chi^#(z).
  2. Strict Hermite-Biehler positivity:
       inf(|E_chi(z)|^2 - |E_chi^#(z)|^2) > 0  and  inf K_chi(z, z) > 0
     on sample C_+ points y in {0.1, 0.5, 1.5}, x in {-8, 0, 5, 14}, with
     >50 certified decimal digits.
  3. Strict de Branges phase monotonicity:
       inf phi'_chi(x) = inf (xi'_chi(x)^2 - xi_chi(x) * xi''_chi(x)) / |E_chi(x)|^2 > 0
     on the real test grid x in [-10, 15], with >50 certified decimal digits.
"""

from __future__ import annotations

import json
import sys
import time
from pathlib import Path
from typing import Any, Dict, List, Tuple

import mpmath as mp

MODULE_DIR = Path(__file__).resolve().parent
ROOT_DIR = MODULE_DIR.parent
SHARED_DIR = ROOT_DIR / "00_shared_spec"
for _p in (str(SHARED_DIR), str(MODULE_DIR)):
    if _p not in sys.path:
        sys.path.insert(0, _p)

from conventions import CHARACTERS, CharacterSpec  # noqa: E402
import iv_hp_core as core  # noqa: E402

mp.iv.dps = core.IV_DPS

TARGET_CHARACTERS: Tuple[str, ...] = ("zeta", "chi_m3", "chi_m4", "chi_5_1", "chi_7_1")
REAL_GRID_STR: Tuple[str, ...] = tuple(str(x) for x in range(-10, 16))
CPLUS_X_STR: Tuple[str, ...] = ("-8", "0", "5", "14")
CPLUS_Y_STR: Tuple[str, ...] = ("0.1", "0.5", "1.5")
SCHWARZ_SPOT_PTS: Tuple[Tuple[str, str], ...] = (("-8", "0.1"), ("0", "0.5"), ("14", "1.5"))


def certify_character_hb(spec: CharacterSpec) -> Dict[str, Any]:
    """Run all 50+ digit interval HB, reality, kernel, and phase checks for one character."""
    I = mp.iv.mpc(0, 1)
    four_pi = mp.iv.mpf(4) * mp.iv.pi
    one = mp.iv.mpf(1)

    # 1. Value at z = 0 and Hadamard parameter B_chi = xi'_chi(0) / xi_chi(0)
    xi0_0, xi1_0, _ = core.iv_xi_chi_and_derivs(spec, mp.iv.mpc(0, 0))
    assert core.iv_pos(xi0_0.real) and core.iv_contains_zero(xi0_0.imag)
    assert core.iv_contains_zero(xi1_0.imag)
    B_chi = xi1_0.real / xi0_0.real
    if spec.is_real:
        assert core.iv_contains_zero(B_chi), f"Real char {spec.name} should have B_chi = 0, got {B_chi}"

    # 2. Real-axis grid x in [-10, 15]: reality identity + strict phi'(x) > 0
    max_imag_xi = mp.mpf(0)
    max_imag_jet = mp.mpf(0)
    real_rows: List[Dict[str, Any]] = []
    min_phi_prime_iv = None
    min_phi_prime_x = None
    max_phi_prime_iv = None
    all_real_imag_enclose_zero = True
    all_phi_prime_pos = True
    min_real_cert_digits = float(core.IV_DPS)

    for x_str in REAL_GRID_STR:
        x_iv = core.iv_rat(x_str)
        x0, x1, x2 = core.iv_xi_chi_and_derivs(spec, x_iv)

        im0_ok = core.iv_contains_zero(x0.imag)
        im1_ok = core.iv_contains_zero(x1.imag)
        im2_ok = core.iv_contains_zero(x2.imag)
        if not (im0_ok and im1_ok and im2_ok):
            all_real_imag_enclose_zero = False

        max_imag_xi = max(max_imag_xi, abs(x0.imag).b)
        max_imag_jet = max(max_imag_jet, abs(x0.imag).b, abs(x1.imag).b, abs(x2.imag).b)

        r0, r1, r2 = x0.real, x1.real, x2.real
        E_abs2 = (r0 ** 2) + (r1 ** 2)
        assert core.iv_pos(E_abs2), f"|E_chi({x_str})|^2 not strictly positive for {spec.name}"
        num_pp = (r1 ** 2) - r0 * r2
        phi_prime = num_pp / E_abs2
        K_xx = num_pp / mp.iv.pi

        if not (core.iv_pos(phi_prime) and core.iv_pos(K_xx)):
            all_phi_prime_pos = False

        pp_enc = core.format_enclosure(phi_prime, sig_digits=54)
        kxx_enc = core.format_enclosure(K_xx, sig_digits=54)
        min_real_cert_digits = min(min_real_cert_digits, pp_enc["certified_digits"], kxx_enc["certified_digits"])

        if min_phi_prime_iv is None or phi_prime.a < min_phi_prime_iv.a:
            min_phi_prime_iv = phi_prime
            min_phi_prime_x = float(x_str)
        if max_phi_prime_iv is None or phi_prime.b > max_phi_prime_iv.b:
            max_phi_prime_iv = phi_prime

        real_rows.append(
            {
                "x": x_str,
                "im_xi_encloses_zero": im0_ok,
                "im_xi_abs_ub": float(abs(x0.imag).b),
                "phi_prime": pp_enc,
                "K_xx": kxx_enc,
            }
        )

    assert all_real_imag_enclose_zero, f"Reality identity failed for {spec.name}"
    assert all_phi_prime_pos, f"Phase monotonicity failed for {spec.name}"

    # 3. C_+ sample grid: HB margin |E|^2 - |E^#|^2 > 0, K(z,z) > 0, Schwarz reflection
    cplus_rows: List[Dict[str, Any]] = []
    all_hb_pos = True
    all_schwarz_enclose_zero = True
    max_schwarz_err = mp.mpf(0)
    max_hb_identity_err = mp.mpf(0)
    min_hb_iv = None
    min_hb_pt = None
    min_K_iv = None
    min_K_pt = None
    min_norm_hb_iv = None
    min_cplus_cert_digits = float(core.IV_DPS)

    spot_set = set(SCHWARZ_SPOT_PTS)
    for y_str in CPLUS_Y_STR:
        y_iv = core.iv_rat(y_str)
        for x_str in CPLUS_X_STR:
            x_iv = core.iv_rat(x_str)
            z_iv = mp.iv.mpc(x_iv, y_iv)
            xi0, xi1, _ = core.iv_xi_chi_and_derivs(spec, z_iv)
            E_val = xi0 + I * xi1
            E_sharp = xi0 - I * xi1

            if (x_str, y_str) in spot_set:
                xi_c, xip_c, _ = core.iv_xi_chi_and_derivs(spec, core.iv_conj(z_iv))
                xi_diff = core.iv_conj(xi_c) - xi0
                E_sharp_direct = core.iv_conj(xi_c + I * xip_c)
                E_diff = E_sharp_direct - E_sharp
                if not (core.iv_c_contains_zero(xi_diff) and core.iv_c_contains_zero(E_diff)):
                    all_schwarz_enclose_zero = False
                max_schwarz_err = max(
                    max_schwarz_err,
                    core.iv_abs(xi_diff).b,
                    core.iv_abs(E_diff).b,
                )

            abs_E2 = core.iv_abs_sq(E_val)
            abs_Es2 = core.iv_abs_sq(E_sharp)
            hb_margin = abs_E2 - abs_Es2
            norm_hb = one - abs_Es2 / abs_E2
            K_zz = hb_margin / (four_pi * y_iv)
            neg_im_logder = -(xi1 / xi0).imag

            hb_id = mp.iv.mpf(4) * core.iv_abs_sq(xi0) * neg_im_logder
            id_diff = hb_margin - hb_id
            assert core.iv_contains_zero(id_diff), (
                f"HB algebraic identity failed for {spec.name} at ({x_str}, {y_str}): {id_diff}"
            )
            max_hb_identity_err = max(max_hb_identity_err, abs(id_diff).b)

            if not (core.iv_pos(hb_margin) and core.iv_pos(K_zz) and core.iv_pos(norm_hb) and core.iv_pos(neg_im_logder)):
                all_hb_pos = False

            hb_enc = core.format_enclosure(hb_margin, sig_digits=54)
            K_enc = core.format_enclosure(K_zz, sig_digits=54)
            nhb_enc = core.format_enclosure(norm_hb, sig_digits=54)
            min_cplus_cert_digits = min(
                min_cplus_cert_digits,
                hb_enc["certified_digits"],
                K_enc["certified_digits"],
                nhb_enc["certified_digits"],
            )

            if min_hb_iv is None or hb_margin.a < min_hb_iv.a:
                min_hb_iv = hb_margin
                min_hb_pt = [float(x_str), float(y_str)]
            if min_K_iv is None or K_zz.a < min_K_iv.a:
                min_K_iv = K_zz
                min_K_pt = [float(x_str), float(y_str)]
            if min_norm_hb_iv is None or norm_hb.a < min_norm_hb_iv.a:
                min_norm_hb_iv = norm_hb

            cplus_rows.append(
                {
                    "x": float(x_str),
                    "y": float(y_str),
                    "hb_margin": hb_enc,
                    "norm_hb_margin": nhb_enc,
                    "K_zz": K_enc,
                }
            )

    assert all_schwarz_enclose_zero, f"Schwarz reflection check failed for {spec.name}"
    assert all_hb_pos, f"Strict HB positivity failed for {spec.name}"

    min_cert_digits = min(min_real_cert_digits, min_cplus_cert_digits)
    assert min_cert_digits >= 50.0, f"Sub-50 digit enclosure for {spec.name}: {min_cert_digits}"

    return {
        "character": spec.name,
        "q": spec.q,
        "a": spec.a,
        "is_real": spec.is_real,
        "xi_0": core.format_enclosure(xi0_0.real, sig_digits=54),
        "B_chi": core.format_enclosure(B_chi, sig_digits=54),
        "reality_identity": {
            "num_real_points": len(REAL_GRID_STR),
            "x_range": [-10, 15],
            "all_im_jets_enclose_zero": all_real_imag_enclose_zero,
            "max_im_xi_ub": float(max_imag_xi),
            "max_im_jet_ub": float(max_imag_jet),
            "all_schwarz_enclose_zero": all_schwarz_enclose_zero,
            "max_schwarz_residual_ub": float(max_schwarz_err),
        },
        "hermite_biehler_positivity": {
            "num_cplus_points": len(cplus_rows),
            "all_strictly_positive": all_hb_pos,
            "max_hb_identity_residual_ub": float(max_hb_identity_err),
            "min_hb_margin": core.format_enclosure(min_hb_iv, sig_digits=54),
            "min_hb_margin_at_z": min_hb_pt,
            "min_K_zz": core.format_enclosure(min_K_iv, sig_digits=54),
            "min_K_zz_at_z": min_K_pt,
            "min_norm_hb_margin": core.format_enclosure(min_norm_hb_iv, sig_digits=54),
            "samples": cplus_rows,
        },
        "phase_monotonicity": {
            "all_phi_prime_strictly_positive": all_phi_prime_pos,
            "min_phi_prime": core.format_enclosure(min_phi_prime_iv, sig_digits=54),
            "min_phi_prime_at_x": min_phi_prime_x,
            "max_phi_prime": core.format_enclosure(max_phi_prime_iv, sig_digits=54),
            "samples": real_rows,
        },
        "min_certified_digits": round(min_cert_digits, 2),
        "passed": bool(
            all_real_imag_enclose_zero and all_schwarz_enclose_zero and all_hb_pos and all_phi_prime_pos and min_cert_digits >= 50.0
        ),
    }


def certify_hermite_biehler() -> Dict[str, Any]:
    """Run Cert 02 across all 5 primary primitive characters at mp.iv.dps = 65."""
    mp.iv.dps = core.IV_DPS
    t_start = time.time()

    results: Dict[str, Any] = {}
    for cname in TARGET_CHARACTERS:
        t0 = time.time()
        spec = CHARACTERS[cname]
        rec = certify_character_hb(spec)
        results[cname] = rec
        hb = rec["hermite_biehler_positivity"]
        pm = rec["phase_monotonicity"]
        print(
            f"[Cert 02] {cname:8s} ({time.time()-t0:.2f}s) | "
            f"max|Im xi|<={rec['reality_identity']['max_im_xi_ub']:.2e}, "
            f"min_HB>={hb['min_hb_margin']['lo_bound']:.3e}, "
            f"min_K>={hb['min_K_zz']['lo_bound']:.3e}, "
            f"min_phi'>={pm['min_phi_prime']['lo_bound']:.4f}, "
            f"min_digits={rec['min_certified_digits']:.1f}",
            flush=True,
        )

    runtime = round(time.time() - t_start, 3)
    all_passed = all(r["passed"] for r in results.values()) and len(results) == len(TARGET_CHARACTERS)

    return {
        "certificate": "cert_02_hermite_biehler",
        "dps": core.IV_DPS,
        "characters": list(TARGET_CHARACTERS),
        "real_grid_x": [int(x) for x in REAL_GRID_STR],
        "cplus_grid": {"x": [int(x) for x in CPLUS_X_STR], "y": [float(y) for y in CPLUS_Y_STR]},
        "runtime_seconds": runtime,
        "summary": {
            "all_reality_enclose_zero": all(r["reality_identity"]["all_im_jets_enclose_zero"] for r in results.values()),
            "all_schwarz_enclose_zero": all(r["reality_identity"]["all_schwarz_enclose_zero"] for r in results.values()),
            "all_hb_strictly_positive": all(r["hermite_biehler_positivity"]["all_strictly_positive"] for r in results.values()),
            "all_phi_prime_strictly_positive": all(r["phase_monotonicity"]["all_phi_prime_strictly_positive"] for r in results.values()),
            "min_certified_digits_overall": min(r["min_certified_digits"] for r in results.values()),
            "max_im_xi_ub_overall": max(r["reality_identity"]["max_im_xi_ub"] for r in results.values()),
            "min_hb_margin_lo_overall": min(r["hermite_biehler_positivity"]["min_hb_margin"]["lo_bound"] for r in results.values()),
            "min_K_zz_lo_overall": min(r["hermite_biehler_positivity"]["min_K_zz"]["lo_bound"] for r in results.values()),
            "min_phi_prime_lo_overall": min(r["phase_monotonicity"]["min_phi_prime"]["lo_bound"] for r in results.values()),
        },
        "all_passed": all_passed,
        "results": results,
    }


def update_partA_json(cert_key: str, cert_payload: Dict[str, Any]) -> Path:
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
    payload = certify_hermite_biehler()
    out_file = update_partA_json("cert_02_hermite_biehler", payload)
    print(f"[Cert 02] Finished in {payload['runtime_seconds']}s; all_passed={payload['all_passed']}; saved {out_file}")
    assert payload["all_passed"], "Cert 02 failed!"
