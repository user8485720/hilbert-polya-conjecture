#!/usr/bin/env python3
"""
Unified Runner for Zero-Trust 65-Digit Computer-Assisted Interval Certificates (C1-C7)
======================================================================================

Usage:
  python3 run_all_certificates.py           # Run C1..C7 in sequence -> certificates_summary.json
  python3 run_all_certificates.py --part-b  # Run C3..C7 only -> cert_partB.json
"""

from __future__ import annotations

import argparse
import importlib
import json
import subprocess
import sys
import time
from pathlib import Path
from typing import Any, Dict, List, Optional, Tuple

OUT_DIR = Path(__file__).resolve().parent
if str(OUT_DIR) not in sys.path:
    sys.path.insert(0, str(OUT_DIR))

CERT_MODULES: List[Tuple[str, str, Optional[str]]] = [
    ("C1", "cert_01_weil_cholesky", None),
    ("C2", "cert_02_hermite_biehler", None),
    ("C3", "cert_03_suzuki_simplicity", "run_certificate_c3"),
    ("C4", "cert_04_prime_operator_spectra", "run_certificate_c4"),
    ("C5", "cert_05_landau_theta_barrier", "run_certificate_c5"),
    ("C6", "cert_06_krein_ghost_elimination", "run_certificate_c6"),
    ("C7", "cert_07_concrete_l2_dirac_gauge", "run_certificate_c7"),
]


def _invoke_certificate(cid: str, mod_name: str, preferred_fn: Optional[str]) -> Dict[str, Any]:
    """Execute one certificate module cleanly and return its structured dictionary."""
    t_start = time.time()
    mod = importlib.import_module(mod_name)
    candidates = [c for c in (
        preferred_fn,
        f"run_certificate_{cid.lower()}",
        f"run_cert_{cid.lower()}",
        f"run_{cid.lower()}",
        "run_certificate",
        "certify",
        "run",
    ) if c]
    for fn_name in candidates:
        fn = getattr(mod, fn_name, None)
        if callable(fn):
            try:
                res = fn()
            except TypeError:
                continue
            if isinstance(res, dict):
                res.setdefault("elapsed_seconds", round(time.time() - t_start, 3))
                return res

    # Subprocess fallback (e.g. script entrypoint populating cert_partA.json)
    script_path = OUT_DIR / f"{mod_name}.py"
    proc = subprocess.run([sys.executable, str(script_path)], check=True, cwd=str(OUT_DIR))
    part_a_path = OUT_DIR / "cert_partA.json"
    if cid in ("C1", "C2") and part_a_path.exists():
        part_a = json.loads(part_a_path.read_text(encoding="utf-8"))
        for key in (cid, cid.lower(), mod_name):
            if key in part_a and isinstance(part_a[key], dict):
                return part_a[key]
        if "certificates" in part_a and isinstance(part_a["certificates"], dict):
            for k, v in part_a["certificates"].items():
                if cid.lower() in k.lower() or mod_name in k.lower():
                    return v
    return {
        "certificate": mod_name,
        "returncode": proc.returncode,
        "all_passed": proc.returncode == 0,
        "elapsed_seconds": round(time.time() - t_start, 3),
    }


def main(argv: Optional[List[str]] = None) -> int:
    parser = argparse.ArgumentParser(description="Run 65-digit interval-arithmetic certificates.")
    parser.add_argument(
        "--part-b",
        action="store_true",
        help="Run Part B certificates (C3..C7) only and write cert_partB.json.",
    )
    args = parser.parse_args(argv)

    t0 = time.time()
    targets = [t for t in CERT_MODULES if t[0] in ("C3", "C4", "C5", "C6", "C7")] if args.part_b else list(CERT_MODULES)
    results: Dict[str, Dict[str, Any]] = {}
    all_passed = True

    print("=" * 72)
    print(
        "Running Part B Certificates (C3..C7)"
        if args.part_b
        else "Running Full Zero-Trust Interval Certificate Suite (C1..C7)"
    )
    print("=" * 72)

    for cid, mod_name, preferred_fn in targets:
        res = _invoke_certificate(cid, mod_name, preferred_fn)
        passed = bool(res.get("all_passed", False))
        if not passed:
            all_passed = False
        results[cid] = res
        print(f"[{cid}] all_passed={passed}, elapsed={res.get('elapsed_seconds', '?')}s")

    total_elapsed = round(time.time() - t0, 3)

    if args.part_b:
        payload = {
            "suite": "hilbert_polya_alpoge_grh_certificates_partB",
            "iv_dps": 65,
            "guaranteed_decimal_digits": 50,
            "all_passed": all_passed,
            "total_elapsed_seconds": total_elapsed,
            "certificates": results,
        }
        out_path = OUT_DIR / "cert_partB.json"
        out_path.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
        print(f"\nSaved Part B summary to {out_path} (all_passed={all_passed}, total={total_elapsed}s)")
    else:
        part_b_only = {k: v for k, v in results.items() if k in ("C3", "C4", "C5", "C6", "C7")}
        part_b_payload = {
            "suite": "hilbert_polya_alpoge_grh_certificates_partB",
            "iv_dps": 65,
            "guaranteed_decimal_digits": 50,
            "all_passed": all(bool(v.get("all_passed", False)) for v in part_b_only.values()),
            "total_elapsed_seconds": round(sum(float(v.get("elapsed_seconds", 0.0)) for v in part_b_only.values()), 3),
            "certificates": part_b_only,
        }
        (OUT_DIR / "cert_partB.json").write_text(json.dumps(part_b_payload, indent=2) + "\n", encoding="utf-8")

        summary_payload = {
            "suite": "hilbert_polya_alpoge_grh_certificates_full",
            "iv_dps": 65,
            "guaranteed_decimal_digits": 50,
            "all_passed": all_passed,
            "total_elapsed_seconds": total_elapsed,
            "certificates": results,
        }
        out_path = OUT_DIR / "certificates_summary.json"
        out_path.write_text(json.dumps(summary_payload, indent=2) + "\n", encoding="utf-8")
        print(f"\nSaved full summary to {out_path} (all_passed={all_passed}, total={total_elapsed}s)")

    return 0 if all_passed else 1


if __name__ == "__main__":
    raise SystemExit(main())
