#!/usr/bin/env python3
"""
Independent Lean 4 kernel & source verification script for `17_lean4_formalization/`.

Checks:
1. Scans every `.lean` source file (with comments and string literals stripped)
   for zero occurrences of `sorry`, `admit`, `axiom`, `unsafe`, `sorryAx`,
   `@[extern]`, and `@[implemented_by]`.
2. Checks `.lake/build/lib/lean/*.olean` existence and mtime freshness for every
   project module.
3. Counts exact lines and theorem/lemma/def/abbrev/structure declarations per file.
4. Executes `lake env lean HilbertPolyaAlpoge/AxiomAudit.lean` live and parses
   every `#print axioms` output line, asserting:
   - Exit code 0, 0 compiler errors, 0 compiler warnings
   - 1-to-1 match with every `#print axioms` directive in `AxiomAudit.lean`
   - All axiom dependencies subset of {`propext`, `Classical.choice`, `Quot.sound`}
   - Zero `sorryAx` or custom axioms
5. Writes strict RFC-8259 JSON to `lean_verification_report.json`.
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
BUILD_LIB = HERE / ".lake" / "build" / "lib" / "lean"
REPORT_PATH = HERE / "lean_verification_report.json"

ALLOWED_AXIOMS: Set[str] = {"propext", "Classical.choice", "Quot.sound"}


def strip_lean_comments_and_strings(text: str) -> str:
    """Strip `--` line comments, nested `/- ... -/` block comments, and `"..."` strings while preserving newlines."""
    out: List[str] = []
    n = len(text)
    i = 0
    block_depth = 0
    in_string = False

    while i < n:
        ch = text[i]
        nxt = text[i + 1] if i + 1 < n else ""

        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                out.append("  ")
                i += 2
            elif ch == "-" and nxt == "/":
                block_depth -= 1
                out.append("  ")
                i += 2
            else:
                out.append("\n" if ch == "\n" else " ")
                i += 1
            continue

        if in_string:
            if ch == "\\" and i + 1 < n:
                out.append("\n" if nxt == "\n" else "  ")
                i += 2
            elif ch == '"':
                in_string = False
                out.append(" ")
                i += 1
            else:
                out.append("\n" if ch == "\n" else " ")
                i += 1
            continue

        if ch == "/" and nxt == "-":
            block_depth = 1
            out.append("  ")
            i += 2
        elif ch == "-" and nxt == "-":
            while i < n and text[i] != "\n":
                out.append(" ")
                i += 1
        elif ch == '"':
            in_string = True
            out.append(" ")
            i += 1
        else:
            out.append(ch)
            i += 1

    return "".join(out)


def find_lake_executable() -> tuple[str, Dict[str, str]]:
    """Locate `lake` and configure clean sandbox-compatible environment variables."""
    env = os.environ.copy()
    extracted_bin = Path("/tmp/lean_extract/lean-4.35.0-darwin_aarch64/bin")
    elan_hp = Path("/tmp/elan_hp")
    if elan_hp.exists():
        env["ELAN_HOME"] = str(elan_hp)
    if extracted_bin.exists() and (extracted_bin / "lake").exists():
        env["PATH"] = f"{extracted_bin}:{env.get('PATH', '/usr/bin:/bin')}"
        return str(extracted_bin / "lake"), env
    lake_which = shutil.which("lake", path=env.get("PATH"))
    if lake_which:
        return lake_which, env
    raise FileNotFoundError("Could not locate `lake` executable.")


def scan_lean_files() -> Dict[str, Any]:
    """Scan all project `.lean` files for forbidden constructs, declaration counts, and `.olean` freshness."""
    root_file = HERE / "HilbertPolyaAlpoge.lean"
    sub_files = sorted((HERE / "HilbertPolyaAlpoge").glob("*.lean"))
    lean_files = ([root_file] if root_file.exists() else []) + sub_files

    decl_re = re.compile(
        r"^[ \t]*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|partial)\s+)*"
        r"(theorem|lemma|def|abbrev|structure)\s+([A-Za-z_][A-Za-z0-9_'.]*)",
        re.MULTILINE,
    )
    forbidden_patterns = {
        "sorry": re.compile(r"\bsorry\b"),
        "admit": re.compile(r"\badmit\b"),
        "axiom": re.compile(r"\baxiom\b"),
        "unsafe": re.compile(r"\bunsafe\b"),
        "sorryAx": re.compile(r"\bsorryAx\b"),
        "extern_attr": re.compile(r"@\[[^\]]*\bextern\b"),
        "implemented_by_attr": re.compile(r"@\[[^\]]*\bimplemented_by\b"),
    }

    per_file: List[Dict[str, Any]] = []
    totals = {
        "files": 0,
        "lines": 0,
        "theorems": 0,
        "lemmas": 0,
        "defs_abbrevs": 0,
        "structures": 0,
        "forbidden_hits": 0,
        "stale_or_missing_oleans": 0,
    }

    for path in lean_files:
        rel = str(path.relative_to(HERE))
        raw = path.read_text(encoding="utf-8")
        line_count = len(raw.splitlines())
        stripped = strip_lean_comments_and_strings(raw)

        hits: Dict[str, List[int]] = {}
        for kind, pat in forbidden_patterns.items():
            line_nums = []
            for m in pat.finditer(stripped):
                ln = stripped[: m.start()].count("\n") + 1
                line_nums.append(ln)
            if line_nums:
                hits[kind] = line_nums

        counts = {"theorem": 0, "lemma": 0, "def": 0, "abbrev": 0, "structure": 0}
        for m in decl_re.finditer(stripped):
            counts[m.group(1)] += 1

        # Determine expected .olean path
        olean_rel = Path(rel).with_suffix(".olean")
        olean_path = BUILD_LIB / olean_rel
        src_mtime = path.stat().st_mtime
        olean_exists = olean_path.exists()
        olean_fresh = olean_exists and (olean_path.stat().st_mtime + 1e-6 >= src_mtime)

        file_forbidden = sum(len(v) for v in hits.values())
        if file_forbidden > 0:
            totals["forbidden_hits"] += file_forbidden
        if not olean_fresh:
            totals["stale_or_missing_oleans"] += 1

        totals["files"] += 1
        totals["lines"] += line_count
        totals["theorems"] += counts["theorem"]
        totals["lemmas"] += counts["lemma"]
        totals["defs_abbrevs"] += counts["def"] + counts["abbrev"]
        totals["structures"] += counts["structure"]

        per_file.append(
            {
                "file": rel,
                "lines": line_count,
                "theorems": counts["theorem"],
                "lemmas": counts["lemma"],
                "theorems_and_lemmas": counts["theorem"] + counts["lemma"],
                "defs_abbrevs": counts["def"] + counts["abbrev"],
                "structures": counts["structure"],
                "forbidden_hits": hits,
                "olean_path": str(olean_path.relative_to(HERE)),
                "olean_exists": olean_exists,
                "olean_fresh": olean_fresh,
                "olean_bytes": olean_path.stat().st_size if olean_exists else 0,
            }
        )

    source_clean = (totals["forbidden_hits"] == 0) and (totals["stale_or_missing_oleans"] == 0)
    return {
        "passed": source_clean,
        "totals": totals,
        "per_file": per_file,
    }


def run_axiom_audit() -> Dict[str, Any]:
    """Run `lake env lean HilbertPolyaAlpoge/AxiomAudit.lean` and verify all kernel axioms."""
    audit_file = HERE / "HilbertPolyaAlpoge" / "AxiomAudit.lean"
    audit_stripped = strip_lean_comments_and_strings(audit_file.read_text(encoding="utf-8"))
    expected_decls = re.findall(r"^\s*#print\s+axioms\s+([A-Za-z0-9_.']+)\s*$", audit_stripped, re.MULTILINE)

    lake_bin, env = find_lake_executable()
    proc = subprocess.run(
        [lake_bin, "env", "lean", "HilbertPolyaAlpoge/AxiomAudit.lean"],
        cwd=str(HERE),
        env=env,
        capture_output=True,
        text=True,
        timeout=180,
    )
    combined = proc.stdout + ("\n" + proc.stderr if proc.stderr else "")

    axiom_re = re.compile(
        r"(?:info:[^\n]*:\s*)?'([^']+)'\s+(?:depends on axioms:\s*\[([^\]]+)\]|does not depend on any axioms)",
        re.DOTALL,
    )
    audited: List[Dict[str, Any]] = []
    disallowed: List[Dict[str, Any]] = []
    for m in axiom_re.finditer(combined):
        decl = m.group(1).strip()
        raw_ax = m.group(2)
        if raw_ax is None:
            axs: List[str] = []
        else:
            axs = [a.strip() for a in raw_ax.split(",") if a.strip()]
        bad = [a for a in axs if a not in ALLOWED_AXIOMS]
        rec = {"declaration": decl, "axioms": axs, "disallowed_axioms": bad}
        audited.append(rec)
        if bad:
            disallowed.append(rec)

    error_lines = [ln for ln in combined.splitlines() if ": error:" in ln or ln.startswith("error:")]
    warning_lines = [ln for ln in combined.splitlines() if ": warning:" in ln or ln.startswith("warning:")]
    has_sorry_ax = ("sorryAx" in combined)

    audited_names = {r["declaration"] for r in audited}
    missing_expected = [d for d in expected_decls if d not in audited_names]

    passed = (
        proc.returncode == 0
        and len(error_lines) == 0
        and len(warning_lines) == 0
        and not has_sorry_ax
        and len(disallowed) == 0
        and len(expected_decls) > 0
        and len(missing_expected) == 0
    )

    return {
        "passed": passed,
        "exit_code": proc.returncode,
        "expected_count": len(expected_decls),
        "audited_count": len(audited),
        "missing_expected_declarations": missing_expected,
        "disallowed_axiom_entries": disallowed,
        "contains_sorryAx": has_sorry_ax,
        "error_lines": error_lines,
        "warning_lines": warning_lines,
        "allowed_axioms": sorted(ALLOWED_AXIOMS),
        "audited_declarations": audited,
    }


def main() -> int:
    t0 = time.time()
    toolchain = (HERE / "lean-toolchain").read_text(encoding="utf-8").strip()
    source_audit = scan_lean_files()
    axiom_audit = run_axiom_audit()
    all_passed = bool(source_audit["passed"] and axiom_audit["passed"])
    elapsed = round(time.time() - t0, 3)

    report = {
        "suite": "hilbert_polya_alpoge_lean4_verification",
        "timestamp_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        "elapsed_seconds": elapsed,
        "lean_toolchain": toolchain,
        "all_passed": all_passed,
        "source_and_build_audit": source_audit,
        "kernel_axiom_audit": axiom_audit,
    }
    REPORT_PATH.write_text(json.dumps(report, indent=2, allow_nan=False) + "\n", encoding="utf-8")

    t = source_audit["totals"]
    print("=" * 72)
    print(f"LEAN 4 FORMALIZATION VERIFICATION ({toolchain})")
    print("=" * 72)
    print(
        f"Files: {t['files']} | Lines: {t['lines']} | Theorems/Lemmas: "
        f"{t['theorems'] + t['lemmas']} ({t['theorems']} thms, {t['lemmas']} lemmas) | "
        f"Defs/Structs: {t['defs_abbrevs'] + t['structures']}"
    )
    print(
        f"Forbidden hits (sorry/admit/axiom/unsafe/extern): {t['forbidden_hits']} | "
        f"Stale/missing .olean: {t['stale_or_missing_oleans']}"
    )
    print(
        f"AxiomAudit declarations checked: {axiom_audit['audited_count']}/{axiom_audit['expected_count']} | "
        f"Disallowed axioms: {len(axiom_audit['disallowed_axiom_entries'])} | "
        f"Warnings: {len(axiom_audit['warning_lines'])} | Errors: {len(axiom_audit['error_lines'])}"
    )
    print(f"VERDICT: {'ALL PASSED' if all_passed else 'FAILED'} in {elapsed}s -> {REPORT_PATH}")
    return 0 if all_passed else 1


if __name__ == "__main__":
    raise SystemExit(main())
