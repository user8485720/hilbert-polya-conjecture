#!/usr/bin/env python3
"""Run finite diagnostics in fresh processes. Strict certification remains open."""
from __future__ import annotations

import argparse
import fcntl
import hashlib
import importlib
import importlib.metadata
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import uuid
from datetime import datetime, timezone

HERE = Path(__file__).resolve().parent
MODULES = {
    "C1": ("cert_01_weil_cholesky", "certify_weil_cholesky", "cert_01_weil_cholesky", ("results", "summary")),
    "C2": ("cert_02_hermite_biehler", "certify_hermite_biehler", "cert_02_hermite_biehler", ("results", "summary")),
    "C3": ("cert_03_suzuki_simplicity", "run_certificate_c3", "C3_suzuki_simplicity", ("screw_function", "trace_power_simplicity")),
    "C4": ("cert_04_prime_operator_spectra", "run_certificate_c4", "C4_prime_operator_spectra", ("matrix_checks", "spectral_enclosures")),
    "C5": ("cert_05_landau_theta_barrier", "run_certificate_c5", "C5_landau_theta_barrier", ("theta_gram_chain", "landau_barriers")),
    "C6": ("cert_06_krein_ghost_elimination", "run_certificate_c6", "C6_krein_ghost_elimination", ("krein_spaces", "lax_phillips_mellin")),
    "C7": ("cert_07_concrete_l2_dirac_gauge", "run_certificate_c7", "C7_concrete_l2_dirac_gauge", ("symplectic_and_gauge", "witten_susy", "wkb_action")),
}
GROUPS = {
    "cert_partA.json": ("C1", "C2"),
    "cert_partB.json": ("C3", "C4", "C5", "C6", "C7"),
    "certificates_summary.json": tuple(MODULES),
}


def utc_now():
    return datetime.now(timezone.utc).isoformat()


def validate(cid, value):
    _, _, name, sections = MODULES[cid]
    if not isinstance(value, dict) or value.get("certificate") != name:
        raise ValueError(f"Missing or incorrect result identity for {cid}")
    if type(value.get("checks_passed")) is not bool:
        raise ValueError(f"Missing boolean checks_passed for {cid}")
    for section in sections:
        if not isinstance(value.get(section), (list, dict)) or not value[section]:
            raise ValueError(f"Missing diagnostic section {cid}.{section}")
    if cid in ("C1", "C2") and len(value["results"]) != 5:
        raise ValueError(f"Expected five character cases for {cid}")
    return value


def worker(cid, destination):
    if sys.flags.optimize:
        raise RuntimeError("Numerical checks require Python assertions")
    module, fn, _, _ = MODULES[cid]
    value = validate(cid, getattr(importlib.import_module(module), fn)())
    with destination.open("x", encoding="utf-8") as out:
        json.dump(value, out, allow_nan=False)


def write_manifest(path, data):
    with tempfile.NamedTemporaryFile(mode="w", dir=path.parent, delete=False, encoding="utf-8") as out:
        tmp = Path(out.name)
        try:
            json.dump(data, out, indent=2, allow_nan=False)
            out.write("\n")
        except BaseException:
            tmp.unlink(missing_ok=True)
            raise
    os.replace(tmp, path)


def run(args):
    selected = GROUPS["cert_partA.json"] if args.part_a else GROUPS["cert_partB.json"] if args.part_b else tuple(MODULES)
    run_id = str(uuid.uuid4())
    started = utc_now()
    sources = [*HERE.glob("*.py"), HERE.parent / "00_shared_spec" / "conventions.py"]
    digests = {os.path.relpath(p, HERE): hashlib.sha256(p.read_bytes()).hexdigest() for p in sorted(sources)}
    versions = {"python": sys.version}
    for pkg in ("mpmath", "numpy", "scipy", "sympy"):
        try:
            versions[pkg] = importlib.metadata.version(pkg)
        except importlib.metadata.PackageNotFoundError:
            versions[pkg] = None
    records = {}

    def publish(final=False):
        for filename, members in GROUPS.items():
            if not set(members).issubset(selected):
                continue
            entries = {cid: records[cid] for cid in members if cid in records}
            complete = len(entries) == len(members)
            status = "in_progress"
            passed = None
            if final:
                status = "error" if not complete or any(e["status"] == "error" for e in entries.values()) else "completed"
                passed = complete and all(e["status"] == "passed" for e in entries.values())
            data = {
                "schema_version": 2, "certification_status": "not_established", "all_passed": False,
                "run_status": status, "diagnostics_passed": passed, "run_id": run_id,
                "started_at_utc": started, "finished_at_utc": utc_now() if final else None,
                "expected_certificates": list(members), "certificates": entries,
                "source_sha256": digests, "runtime_versions": versions,
                "historical_record": f"historical/{filename}",
            }
            write_manifest(HERE / filename, data)

    publish()
    with tempfile.TemporaryDirectory(prefix="finite-diagnostics-") as scratch:
        for cid in selected:
            output = Path(scratch) / cid
            try:
                if sys.flags.optimize:
                    raise RuntimeError("Numerical checks require Python assertions")
                subprocess.run([sys.executable, str(Path(__file__).resolve()), "--worker", cid, str(output)], check=True)
                result = validate(cid, json.loads(output.read_text(encoding="utf-8")))
                records[cid] = {"status": "passed" if result["checks_passed"] else "failed", "diagnostic": result}
            except Exception as exc:
                records[cid] = {"status": "error", "error": f"{type(exc).__name__}: {exc}"}
            publish()
    publish(final=True)
    if not all(records[cid]["status"] == "passed" for cid in selected):
        print("At least one finite diagnostic failed or stopped.", file=sys.stderr)
        return 1
    print("All requested finite diagnostics passed. The theorem-level certification remains open.")
    return 0 if args.diagnostics_only else 2


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    scope = parser.add_mutually_exclusive_group()
    scope.add_argument("--part-a", action="store_true")
    scope.add_argument("--part-b", action="store_true")
    parser.add_argument("--diagnostics-only", action="store_true", help="Return success for the selected finite checks")
    parser.add_argument("--worker", nargs=2, metavar=("ID", "PATH"), help=argparse.SUPPRESS)
    args = parser.parse_args()
    if args.worker:
        worker(args.worker[0], Path(args.worker[1]))
        return 0
    with (HERE / ".run.lock").open("a") as lock:
        try:
            fcntl.flock(lock.fileno(), fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            parser.exit(1, "A diagnostic run already holds the output lock.\n")
        return run(args)


if __name__ == "__main__":
    raise SystemExit(main())
