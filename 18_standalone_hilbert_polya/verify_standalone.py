#!/usr/bin/env python3
"""
Verification & audit script for `18_standalone_hilbert_polya/`.

Checks:
1. Scans every `.lean` file in `src/` and `scripts/` (stripping `--` comments,
   nested `/- ... -/` block comments, and string literals) for zero occurrences
   of `sorry`, `admit`, `axiom`, `unsafe`, `sorryAx`, `@[extern]`, and `@[implemented_by]`.
2. Verifies `.lake/build/lib/lean/<Module>.olean` exists and is at least as fresh
   as the corresponding `.lean` source file for every file in `src/`.
3. Computes exact line counts (total lines & non-blank code lines) broken down by:
   - New Hilbert–Pólya interface & bridge (`Statements.lean`, `HilbertPolya.lean`, `Main.lean`)
   - Deeper Hilbert–Pólya constructive synthesis (`SatisfyingHilbertPolya.lean`)
   - Compact GRH engine (`src/Lib/**`, `src/New/**`)
   - Combined standalone project
4. Runs `lake env lean scripts/PrintAxioms.lean` live and verifies all 10 headline
   declarations depend strictly on `⊆ {"propext", "Classical.choice", "Quot.sound"}`
   with zero `sorryAx` and zero compiler errors.
5. Writes strict RFC-8259 JSON to `standalone_verification_report.json`.
"""

from __future__ import annotations

import json
import os
import re
import shutil
import subprocess
import time
from pathlib import Path
from typing import Any, Dict, List, Set

HERE = Path(__file__).resolve().parent
SRC_DIR = HERE / "src"
SCRIPTS_DIR = HERE / "scripts"
BUILD_LIB = HERE / ".lake" / "build" / "lib" / "lean"
REPORT_PATH = HERE / "standalone_verification_report.json"

ALLOWED_AXIOMS: Set[str] = {"propext", "Classical.choice", "Quot.sound"}


def strip_lean_comments_and_strings(text: str) -> str:
    """Strip `--` line comments, nested `/- ... -/` block comments, and `"..."` strings."""
    out: List[str] = []
    n = len(text)
    i = 0
    depth = 0
    in_str = False
    while i < n:
        ch = text[i]
        nxt = text[i + 1] if i + 1 < n else ""
        if depth > 0:
            if ch == "/" and nxt == "-":
                depth += 1
                out.append("  ")
                i += 2
            elif ch == "-" and nxt == "/":
                depth -= 1
                out.append("  ")
                i += 2
            else:
                out.append("\n" if ch == "\n" else " ")
                i += 1
            continue
        if in_str:
            if ch == "\\" and i + 1 < n:
                out.append("\n" if nxt == "\n" else "  ")
                i += 2
            elif ch == '"':
                in_str = False
                out.append(" ")
                i += 1
            else:
                out.append("\n" if ch == "\n" else " ")
                i += 1
            continue
        if ch == "/" and nxt == "-":
            depth = 1
            out.append("  ")
            i += 2
        elif ch == "-" and nxt == "-":
            while i < n and text[i] != "\n":
                out.append(" ")
                i += 1
        elif ch == '"':
            in_str = True
            out.append(" ")
            i += 1
        else:
            out.append(ch)
            i += 1
    return "".join(out)


def find_lake_executable() -> tuple[str, Dict[str, str]]:
    """Locate `lake` executable with preconfigured sandbox `ELAN_HOME`."""
    env = os.environ.copy()
    elan_hp = Path("/tmp/elan_hp")
    if elan_hp.exists():
        env["ELAN_HOME"] = str(elan_hp)
    ext_bin = Path("/tmp/lean_extract/lean-4.35.0-darwin_aarch64/bin")
    if ext_bin.exists() and (ext_bin / "lake").exists():
        env["PATH"] = f"{ext_bin}:{env.get('PATH', '/usr/bin:/bin')}"
        return str(ext_bin / "lake"), env
    lake_bin = shutil.which("lake", path=env.get("PATH"))
    if lake_bin:
        return lake_bin, env
    raise FileNotFoundError("Could not locate `lake` executable.")


def scan_sources() -> Dict[str, Any]:
    """Scan all `.lean` files under `src/` and `scripts/`."""
    forbidden_patterns = {
        "sorry": re.compile(r"\bsorry\b"),
        "admit": re.compile(r"\badmit\b"),
        "axiom": re.compile(r"\baxiom\b"),
        "unsafe": re.compile(r"\bunsafe\b"),
        "sorryAx": re.compile(r"\bsorryAx\b"),
        "extern_attr": re.compile(r"@\[[^\]]*\bextern\b"),
        "implemented_by_attr": re.compile(r"@\[[^\]]*\bimplemented_by\b"),
    }

    src_files = sorted(SRC_DIR.rglob("*.lean"))
    script_files = sorted(SCRIPTS_DIR.rglob("*.lean")) if SCRIPTS_DIR.exists() else []

    forbidden_hits: List[Dict[str, Any]] = []
    stale_or_missing_oleans: List[str] = []

    breakdown = {
        "hp_bridge": {"files": 0, "total_lines": 0, "nonblank_code_lines": 0, "per_file": {}},
        "hp_satisfying": {"files": 0, "total_lines": 0, "nonblank_code_lines": 0, "per_file": {}},
        "grh_lib": {"files": 0, "total_lines": 0, "nonblank_code_lines": 0},
        "grh_new": {"files": 0, "total_lines": 0, "nonblank_code_lines": 0},
        "scripts": {"files": 0, "total_lines": 0, "nonblank_code_lines": 0},
    }

    for p in src_files + script_files:
        raw = p.read_text(encoding="utf-8")
        stripped = strip_lean_comments_and_strings(raw)
        n_lines = len(raw.splitlines())
        n_code = sum(1 for ln in stripped.splitlines() if ln.strip())

        for kind, pat in forbidden_patterns.items():
            matches = [stripped[: m.start()].count("\n") + 1 for m in pat.finditer(stripped)]
            if matches:
                forbidden_hits.append({"file": str(p.relative_to(HERE)), "kind": kind, "lines": matches})

        if p.is_relative_to(SRC_DIR):
            rel_src = p.relative_to(SRC_DIR)
            olean_p = BUILD_LIB / rel_src.with_suffix(".olean")
            if not olean_p.exists() or (olean_p.stat().st_mtime + 1e-6 < p.stat().st_mtime):
                stale_or_missing_oleans.append(str(rel_src))

            rel_str = str(rel_src)
            if rel_str in ("Statements.lean", "HilbertPolya.lean", "Main.lean"):
                b = breakdown["hp_bridge"]
                b["files"] += 1
                b["total_lines"] += n_lines
                b["nonblank_code_lines"] += n_code
                b["per_file"][rel_str] = {
                    "total_lines": n_lines,
                    "nonblank_code_lines": n_code,
                    "olean_bytes": olean_p.stat().st_size if olean_p.exists() else 0,
                }
            elif rel_str == "SatisfyingHilbertPolya.lean":
                b = breakdown["hp_satisfying"]
                b["files"] += 1
                b["total_lines"] += n_lines
                b["nonblank_code_lines"] += n_code
                b["per_file"][rel_str] = {
                    "total_lines": n_lines,
                    "nonblank_code_lines": n_code,
                    "olean_bytes": olean_p.stat().st_size if olean_p.exists() else 0,
                }
            elif rel_str.startswith("Lib/"):
                breakdown["grh_lib"]["files"] += 1
                breakdown["grh_lib"]["total_lines"] += n_lines
                breakdown["grh_lib"]["nonblank_code_lines"] += n_code
            elif rel_str.startswith("New/"):
                breakdown["grh_new"]["files"] += 1
                breakdown["grh_new"]["total_lines"] += n_lines
                breakdown["grh_new"]["nonblank_code_lines"] += n_code
        else:
            breakdown["scripts"]["files"] += 1
            breakdown["scripts"]["total_lines"] += n_lines
            breakdown["scripts"]["nonblank_code_lines"] += n_code

    total_src_files = (
        breakdown["hp_bridge"]["files"]
        + breakdown["hp_satisfying"]["files"]
        + breakdown["grh_lib"]["files"]
        + breakdown["grh_new"]["files"]
    )
    total_src_lines = (
        breakdown["hp_bridge"]["total_lines"]
        + breakdown["hp_satisfying"]["total_lines"]
        + breakdown["grh_lib"]["total_lines"]
        + breakdown["grh_new"]["total_lines"]
    )
    total_src_code = (
        breakdown["hp_bridge"]["nonblank_code_lines"]
        + breakdown["hp_satisfying"]["nonblank_code_lines"]
        + breakdown["grh_lib"]["nonblank_code_lines"]
        + breakdown["grh_new"]["nonblank_code_lines"]
    )

    passed = len(forbidden_hits) == 0 and len(stale_or_missing_oleans) == 0
    return {
        "passed": passed,
        "total_src_files": total_src_files,
        "total_src_lines": total_src_lines,
        "total_src_nonblank_code_lines": total_src_code,
        "breakdown": breakdown,
        "forbidden_hits": forbidden_hits,
        "stale_or_missing_oleans": stale_or_missing_oleans,
    }


def run_print_axioms() -> Dict[str, Any]:
    """Execute `lake env lean scripts/PrintAxioms.lean` and check all axiom lists."""
    expected_decls = [
        "hilbertPolya",
        "generalizedHilbertPolya",
        "hilbertPolya_iff_riemannHypothesis",
        "generalizedHilbertPolya_iff_dirichletGRH",
        "riemannHypothesis",
        "riemannZeta_eq_zero_re",
        "LFunction_ne_zero_of_half_lt_re",
        "LFunction_eq_zero_re",
        "LFunction_eq_zero_re_of_isPrimitive",
        "SatisfyingHP.satisfying_hilbert_polya_master",
    ]
    lake_bin, env = find_lake_executable()
    proc = subprocess.run(
        [lake_bin, "env", "lean", "scripts/PrintAxioms.lean"],
        cwd=str(HERE),
        env=env,
        capture_output=True,
        text=True,
        timeout=300,
    )
    combined = proc.stdout + ("\n" + proc.stderr if proc.stderr else "")
    ax_re = re.compile(
        r"(?:info:[^\n]*:\s*)?'([^']+)'\s+(?:depends on axioms:\s*\[([^\]]+)\]|does not depend on any axioms)",
        re.DOTALL,
    )
    audited: List[Dict[str, Any]] = []
    disallowed: List[Dict[str, Any]] = []
    for m in ax_re.finditer(combined):
        decl = m.group(1).strip()
        raw_ax = m.group(2)
        axs = [] if raw_ax is None else [a.strip() for a in raw_ax.split(",") if a.strip()]
        bad = [a for a in axs if a not in ALLOWED_AXIOMS]
        rec = {"declaration": decl, "axioms": axs, "disallowed": bad}
        audited.append(rec)
        if bad:
            disallowed.append(rec)

    err_lines = [ln for ln in combined.splitlines() if ": error:" in ln or ln.startswith("error:")]
    has_sorry_ax = "sorryAx" in combined
    found_names = {r["declaration"] for r in audited}
    missing = [d for d in expected_decls if d not in found_names]

    passed = (
        proc.returncode == 0
        and len(err_lines) == 0
        and not has_sorry_ax
        and len(disallowed) == 0
        and len(missing) == 0
    )
    return {
        "passed": passed,
        "exit_code": proc.returncode,
        "expected_count": len(expected_decls),
        "audited_count": len(audited),
        "missing_declarations": missing,
        "disallowed_axioms": disallowed,
        "contains_sorryAx": has_sorry_ax,
        "error_lines": err_lines,
        "audited_declarations": audited,
    }


def main() -> int:
    t0 = time.time()
    toolchain = (HERE / "lean-toolchain").read_text(encoding="utf-8").strip()
    src_audit = scan_sources()
    ax_audit = run_print_axioms()
    all_passed = bool(src_audit["passed"] and ax_audit["passed"])
    elapsed = round(time.time() - t0, 3)

    report = {
        "suite": "standalone_hilbert_polya_lean4_verification",
        "timestamp_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        "elapsed_seconds": elapsed,
        "lean_toolchain": toolchain,
        "all_passed": all_passed,
        "source_and_build_audit": src_audit,
        "kernel_axiom_audit": ax_audit,
    }
    REPORT_PATH.write_text(json.dumps(report, indent=2, allow_nan=False) + "\n", encoding="utf-8")

    b = src_audit["breakdown"]
    print("=" * 72)
    print(f"STANDALONE HILBERT-POLYA LEAN 4 VERIFICATION ({toolchain})")
    print("=" * 72)
    print(
        f"Total src files: {src_audit['total_src_files']} | "
        f"Total lines: {src_audit['total_src_lines']} | "
        f"Non-blank code lines: {src_audit['total_src_nonblank_code_lines']}"
    )
    print(
        f"HP bridge (Statements + HilbertPolya + Main): "
        f"{b['hp_bridge']['total_lines']} lines ({b['hp_bridge']['nonblank_code_lines']} code lines)"
    )
    print(
        f"HP synthesis (SatisfyingHilbertPolya): "
        f"{b['hp_satisfying']['total_lines']} lines ({b['hp_satisfying']['nonblank_code_lines']} code lines)"
    )
    print(
        f"Forbidden hits: {len(src_audit['forbidden_hits'])} | "
        f"Stale/missing .olean: {len(src_audit['stale_or_missing_oleans'])}"
    )
    print(
        f"PrintAxioms checked: {ax_audit['audited_count']}/{ax_audit['expected_count']} | "
        f"Disallowed axioms: {len(ax_audit['disallowed_axioms'])} | "
        f"sorryAx: {ax_audit['contains_sorryAx']}"
    )
    print(f"VERDICT: {'ALL PASSED' if all_passed else 'FAILED'} in {elapsed}s -> {REPORT_PATH}")
    return 0 if all_passed else 1


if __name__ == "__main__":
    raise SystemExit(main())
