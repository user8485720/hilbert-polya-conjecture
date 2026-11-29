#!/usr/bin/env python3
"""
Module 14. Six checks of the repository's source, examples, and released artifacts.

The AST scan checks listed names in selected Python functions. The independent
mpmath examples use 55 decimal working digits. The remaining checks inspect
reported metrics, figure headers, TeX compilation, selected sign conventions
and the conditional declarations in Lean module 17. Read referee_audit_report.md
for scope, archived evidence and reproduction instructions.
"""

from __future__ import annotations

import argparse
import hashlib
import ast
import json
import math
import os
import re
import shutil
import subprocess
import tempfile
import time
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Set, Tuple

import mpmath as mp

AUDIT_DIR = Path(__file__).resolve().parent
RESEARCH_DIR = AUDIT_DIR.parent
PAPER_DIR = RESEARCH_DIR.parent / "paper"

MODULE_OUTPUTS = {
    "01": "01_alpoge_grh_architecture/landau_dichotomy_results.json",
    "02": "02_positivity_transfer_functor/positivity_transfer.json",
    "03": "03_weil_gns_dilation_operator/weil_matrix_results.json",
    "04": "04_multiplicity_obstruction_and_fock_lift/multiplicity_results.json",
    "05": "05_hermite_biehler_de_branges/hb_phase_results.json",
    "06": "06_canonical_dirac_hamiltonians/canonical_hamiltonians.json",
    "07": "07_suzuki_compressions_simplicity/suzuki_simplicity.json",
    "08": "08_connes_adelic_spectral_triple/adelic_dedekind_results.json",
    "09": "09_prime_only_spectral_numerics/prime_eigenvalues.json",
    "10": "10_berry_keating_semiclassical_gue/weyl_det_results.json",
    "11": "11_automorphic_gln_extension/gln_test_cases.json",
    "15": "15_explanatory_krein_ghost_operator/krein_ghost_results.json",
    "16": "16_concrete_l2_dirac_schrodinger/concrete_l2_results.json",
}

FORBIDDEN_SYMBOLS: Tuple[str, ...] = (
    "zetazero",
    "find_l_zeros",
    "dirichlet_L_mp",
    "xi_chi_mp",
    "completed_Lambda_mp",
    "reference_zeros_for_validation_only",
)


# =============================================================================
# PILLAR 1: AST & SOURCE ANTI-CIRCULARITY AUDIT
# =============================================================================

def _extract_docstring_nodes(tree: ast.AST) -> Set[int]:
    """Return AST node ids of module/class/function docstring Expr/Constant nodes."""
    doc_ids: Set[int] = set()
    for node in ast.walk(tree):
        if isinstance(node, (ast.Module, ast.ClassDef, ast.FunctionDef, ast.AsyncFunctionDef)):
            body = getattr(node, "body", [])
            if body and isinstance(body[0], ast.Expr) and isinstance(body[0].value, ast.Constant):
                if isinstance(body[0].value.value, str):
                    doc_ids.add(id(body[0].value))
    return doc_ids


def _scan_node_for_forbidden(node: ast.AST, doc_ids: Set[int]) -> List[Dict[str, Any]]:
    """Scan an AST subtree for any identifier, attribute, import, or path/call string matching forbidden symbols."""
    hits: List[Dict[str, Any]] = []
    dangerous_calls = {"open", "Path", "read_text", "import_module", "__import__", "getattr", "exec", "eval"}
    call_arg_str_ids: Set[int] = set()
    for sub in ast.walk(node):
        if isinstance(sub, ast.Call):
            cname = None
            if isinstance(sub.func, ast.Name):
                cname = sub.func.id
            elif isinstance(sub.func, ast.Attribute):
                cname = sub.func.attr
            if cname in dangerous_calls:
                for arg in list(sub.args) + [kw.value for kw in sub.keywords]:
                    for sub2 in ast.walk(arg):
                        if isinstance(sub2, ast.Constant) and isinstance(sub2.value, str):
                            call_arg_str_ids.add(id(sub2))

    for sub in ast.walk(node):
        if id(sub) in doc_ids:
            continue
        if isinstance(sub, ast.Name) and sub.id in FORBIDDEN_SYMBOLS:
            hits.append({"line": getattr(sub, "lineno", None), "kind": "name", "symbol": sub.id})
        elif isinstance(sub, ast.Attribute) and sub.attr in FORBIDDEN_SYMBOLS:
            hits.append({"line": getattr(sub, "lineno", None), "kind": "attr", "symbol": sub.attr})
        elif isinstance(sub, ast.Import):
            for alias in sub.names:
                for f in FORBIDDEN_SYMBOLS:
                    if f in alias.name:
                        hits.append({"line": sub.lineno, "kind": "import", "symbol": alias.name})
        elif isinstance(sub, ast.ImportFrom):
            mod = sub.module or ""
            for alias in sub.names:
                for f in FORBIDDEN_SYMBOLS:
                    if f in alias.name or f in mod:
                        hits.append({"line": sub.lineno, "kind": "import_from", "symbol": f"{mod}.{alias.name}"})
        elif isinstance(sub, ast.Constant) and isinstance(sub.value, str):
            sval = sub.value.strip()
            for f in FORBIDDEN_SYMBOLS:
                is_path_or_symbol = (
                    sval == f
                    or (f in sval and id(sub) in call_arg_str_ids)
                    or (" " not in sval and f in sval and (sval.endswith(".json") or "/" in sval or "\\" in sval))
                )
                if is_path_or_symbol:
                    hits.append({"line": getattr(sub, "lineno", None), "kind": "string_literal", "symbol": f})
    return hits


def _collect_called_names(node: ast.AST) -> Set[str]:
    """Collect simple function/method names invoked inside an AST subtree."""
    called: Set[str] = set()
    for sub in ast.walk(node):
        if isinstance(sub, ast.Call):
            fn = sub.func
            if isinstance(fn, ast.Name):
                called.add(fn.id)
            elif isinstance(fn, ast.Attribute):
                called.add(fn.attr)
    return called


def _collect_ordered_calls(fn_node: ast.FunctionDef) -> List[Tuple[int, str]]:
    """Return ordered (lineno, callee_name) statements in a function body."""
    calls: List[Tuple[int, str]] = []
    for sub in ast.walk(fn_node):
        if isinstance(sub, ast.Call):
            if isinstance(sub.func, ast.Name):
                calls.append((sub.lineno, sub.func.id))
            elif isinstance(sub, ast.Call) and isinstance(sub.func, ast.Attribute):
                calls.append((sub.lineno, sub.func.attr))
    calls.sort(key=lambda x: x[0])
    return calls


def _check_07_codim1_isolation(tree: ast.Module) -> Dict[str, Any]:
    """Inspect the named restriction, matrix copies and direct assignment dependencies."""
    solve_fn = next(n for n in tree.body if isinstance(n, ast.FunctionDef)
                    and n.name == "solve_compressed_operator")
    tracked = {"sub_indices", "G_sub", "M_sub", "B_sub", "Ls", "Lsinv", "lam_sub", "lam_sub_sorted"}
    dependencies: Dict[str, Set[str]] = {}
    required_assignments = {
        "idx0": "ms.index(0)",
        "sub_indices": "[i for i in range(N) if i != idx0]",
        "M[idx0, idx0]": "M00",
        "G_sub[ii, jj]": "G[i, j]",
        "M_sub[ii, jj]": "M[i, j]",
    }
    observed = set()
    for stmt in ast.walk(solve_fn):
        if not isinstance(stmt, (ast.Assign, ast.AugAssign)):
            continue
        targets = stmt.targets if isinstance(stmt, ast.Assign) else [stmt.target]
        for target in targets:
            name = ast.unparse(target)
            if required_assignments.get(name) == ast.unparse(stmt.value):
                observed.add(name)
            base = target.value if isinstance(target, ast.Subscript) else target
            if isinstance(base, ast.Name) and base.id in tracked:
                deps = dependencies.setdefault(base.id, set())
                deps.update(n.id for n in ast.walk(stmt.value) if isinstance(n, ast.Name))

    forbidden = {"c0_log_deriv", "M00", "S_moments", *FORBIDDEN_SYMBOLS}
    leaks = {k: sorted(v & forbidden) for k, v in dependencies.items() if v & forbidden}
    missing = sorted(required_assignments.keys() - observed)
    return {
        "codim1_variables_checked": sorted(dependencies),
        "direct_assignment_dependencies": {k: sorted(v) for k, v in dependencies.items()},
        "missing_expected_assignments": missing,
        "direct_forbidden_dependencies": leaks,
        "source_pattern_check_passed": not missing and not leaks and tracked == dependencies.keys(),
    }


def run_pillar_1_ast_audit() -> Dict[str, Any]:
    """Run AST anti-circularity audit on all prime-only constructors and helpers."""
    targets = [
        {
            "relpath": "03_weil_gns_dilation_operator/weil_gns_operator.py",
            "posthoc_fns": set(),
            "taylor_jet_fns": set(),
            "constructor_fns": [
                "eval_cosine_legendre_basis",
                "compute_convolution_at_x",
                "precompute_geometry",
                "assemble_weil_matrices",
                "analyze_operator_case",
                "run_benchmark_suite",
            ],
            "entry_fn": "run_benchmark_suite",
        },
        {
            "relpath": "04_multiplicity_obstruction_and_fock_lift/fejer_weil_multiplicity.py",
            "posthoc_fns": {"post_hoc_validation_against_reference_zeros"},
            "taylor_jet_fns": set(),
            "constructor_fns": [
                "fejer_kernel_mp",
                "hann_fejer_kernel_mp",
                "archimedean_xspace_mp",
                "arithmetic_fejer_multiplicity_mp",
                "fast_fejer_scan",
                "arithmetic_dedekind_Qsqrt5_mp",
                "fast_s3_dedekind_scan",
                "arithmetic_s3_dedekind_mp",
                "extract_prime_only_spectrum_and_layers",
                "verify_graded_fock_trace_on_gaussian",
                "run_prime_only_computations",
            ],
            "entry_fn": "main",
        },
        {
            "relpath": "06_canonical_dirac_hamiltonians/canonical_hamiltonian_kgl.py",
            "posthoc_fns": {"xi_chi_safe", "verify_suzuki_inner_function"},
            "taylor_jet_fns": set(),
            "constructor_fns": [
                "eval_bspline_cubic",
                "eval_tent",
                "_arch_screw_curve_no_pole",
                "_get_arch_screw_spline",
                "suzuki_screw_function",
                "kgl_accelerant_bspline",
                "solve_kgl_and_reconstruct_hamiltonian",
                "propagate_canonical_ode",
            ],
            "entry_fn": "run_full_verification",
        },
        {
            "relpath": "07_suzuki_compressions_simplicity/suzuki_simplicity_test.py",
            "posthoc_fns": {"validate_against_reference_zeros"},
            "taylor_jet_fns": {"compute_taylor_moments"},
            "constructor_fns": [
                "frequency_index_grid",
                "precompute_tau_geometry",
                "_archimedean_M00_nonzero_z0",
                "solve_compressed_operator",
                "taylor_vs_prime_diagnostic",
            ],
            "entry_fn": "main",
        },
        {
            "relpath": "09_prime_only_spectral_numerics/prime_only_hp_solver.py",
            "posthoc_fns": {"compare_with_reference_zeros"},
            "taylor_jet_fns": set(),
            "constructor_fns": [
                "build_arch_nodes",
                "precompute_window_geometry",
                "assemble_prime_only_matrices",
                "diagonalize_prime_only",
                "solve_all_prime_only",
            ],
            "entry_fn": "main",
        },
        {
            "relpath": "15_explanatory_krein_ghost_operator/krein_ghost_hp_operator.py",
            "posthoc_fns": {"posthoc_validate_with_l_functions"},
            "taylor_jet_fns": set(),
            "constructor_fns": [
                "precompute_legendre_geometry",
                "assemble_legendre_matrices",
                "assemble_carrier_matrices",
                "run_experiment_1",
                "eval_odd_wavepacket_true_norm",
                "run_experiment_2",
                "arithmetic_mellin_truncated",
                "run_experiment_3",
            ],
            "entry_fn": "main",
        },
        {
            "relpath": "16_concrete_l2_dirac_schrodinger/concrete_l2_hamiltonians.py",
            "posthoc_fns": {"posthoc_validate_zeros"},
            "taylor_jet_fns": set(),
            "constructor_fns": [
                "compute_iwasawa_dirac_gauge",
                "verify_unitary_ode_equivalence",
                "kgl_accelerant_with_prime_cutoff",
                "solve_causal_potential_from_accelerant",
                "run_part_b_causal_locality",
                "run_part_c_soliton_vs_alpoge",
                "solve_sturm_liouville_neumann",
                "run_part_d_semiclassical_confining",
            ],
            "entry_fn": "main",
        },
    ]

    # 1. Verify prime-only helpers inside 00_shared_spec/conventions.py
    conv_path = RESEARCH_DIR / "00_shared_spec" / "conventions.py"
    conv_tree = ast.parse(conv_path.read_text(), filename=str(conv_path))
    conv_docs = _extract_docstring_nodes(conv_tree)
    conv_fns = {n.name: n for n in conv_tree.body if isinstance(n, ast.FunctionDef)}
    prime_safe_conv_helpers = [
        "build_character_catalog",
        "mp_chi_val",
        "von_mangoldt_table",
        "A_inf_freq",
        "A_inf_xspace",
        "T_chi_arithmetic",
    ]
    conv_leaks: Dict[str, Any] = {}
    for fname in prime_safe_conv_helpers:
        fnode = conv_fns[fname]
        hits = _scan_node_for_forbidden(fnode, conv_docs)
        callees = _collect_called_names(fnode)
        if hits or (callees & set(FORBIDDEN_SYMBOLS)):
            conv_leaks[fname] = {"hits": hits, "forbidden_callees": sorted(callees & set(FORBIDDEN_SYMBOLS))}

    # 2. Audit all 7 primary constructor files
    file_reports: Dict[str, Any] = {}
    all_passed = (len(conv_leaks) == 0)

    for spec in targets:
        rel = spec["relpath"]
        fpath = RESEARCH_DIR / rel
        src = fpath.read_text()
        tree = ast.parse(src, filename=str(fpath))
        doc_ids = _extract_docstring_nodes(tree)
        fn_nodes = {n.name: n for n in tree.body if isinstance(n, ast.FunctionDef)}

        # Top-level non-function statements (imports, constants, if __name__)
        top_hits: List[Dict[str, Any]] = []
        for stmt in tree.body:
            if not isinstance(stmt, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
                top_hits.extend(_scan_node_for_forbidden(stmt, doc_ids))

        # Per-function hits & call graph
        fn_hits: Dict[str, List[Dict[str, Any]]] = {}
        call_graph: Dict[str, Set[str]] = {}
        for fname, fnode in fn_nodes.items():
            hits = _scan_node_for_forbidden(fnode, doc_ids)
            if hits:
                fn_hits[fname] = hits
            call_graph[fname] = _collect_called_names(fnode)

        allowed_fns = spec["posthoc_fns"] | spec["taylor_jet_fns"]

        # Transitive reachability from each prime-only constructor to any allowed/forbidden fn
        def reachable_forbidden(start: str) -> List[str]:
            seen: Set[str] = set()
            stack = [start]
            bad: List[str] = []
            while stack:
                cur = stack.pop()
                if cur in seen:
                    continue
                seen.add(cur)
                if cur in fn_hits and cur not in allowed_fns:
                    bad.append(f"{cur}:direct_hit")
                if cur in allowed_fns:
                    bad.append(f"{cur}:reached_posthoc_or_taylor")
                for nxt in call_graph.get(cur, set()):
                    if nxt in fn_nodes and nxt not in seen:
                        stack.append(nxt)
            return sorted(set(bad))

        constructor_leaks: Dict[str, Any] = {}
        for cfn in spec["constructor_fns"]:
            if cfn not in fn_nodes:
                constructor_leaks[cfn] = ["MISSING_FUNCTION"]
            else:
                rbad = reachable_forbidden(cfn)
                if rbad:
                    constructor_leaks[cfn] = rbad

        # Any unexpected function outside allowed_fns with hits?
        unexpected_fn_hits = {
            k: v for k, v in fn_hits.items() if k not in allowed_fns
        }

        # Verify execution ordering in entry_fn: no constructor called AFTER posthoc_fn
        entry_name = spec["entry_fn"]
        entry_order_ok = entry_name in fn_nodes
        entry_calls: List[Tuple[int, str]] = []
        if entry_name in fn_nodes and spec["posthoc_fns"]:
            entry_calls = _collect_ordered_calls(fn_nodes[entry_name])
            posthoc_lines = [ln for ln, nm in entry_calls if nm in spec["posthoc_fns"]]
            constructor_lines = [ln for ln, nm in entry_calls if nm in spec["constructor_fns"]]
            entry_order_ok = bool(posthoc_lines and constructor_lines and min(posthoc_lines) > max(constructor_lines))

        extra_07 = _check_07_codim1_isolation(tree) if rel.startswith("07_") else None
        extra_07_ok = True if extra_07 is None else extra_07["source_pattern_check_passed"]

        file_ok = (
            len(top_hits) == 0
            and len(unexpected_fn_hits) == 0
            and len(constructor_leaks) == 0
            and entry_order_ok
            and extra_07_ok
        )
        if not file_ok:
            all_passed = False

        file_reports[rel] = {
            "passed": file_ok,
            "top_level_forbidden_hits": top_hits,
            "unexpected_function_hits": unexpected_fn_hits,
            "constructor_transitive_leaks": constructor_leaks,
            "documented_posthoc_or_taylor_hits": {k: v for k, v in fn_hits.items() if k in allowed_fns},
            "entry_source_order_check_passed": entry_order_ok,
            "codim1_assignment_check": extra_07,
        }

    # 3. Also audit prime-only certificate scripts in 12_computer_certificates/
    cert_reports: Dict[str, Any] = {}
    cert_targets = {
        "12_computer_certificates/cert_01_weil_cholesky.py": set(),
        "12_computer_certificates/cert_03_suzuki_simplicity.py": {"iv_enclose_lowest_zero"},
        "12_computer_certificates/cert_04_prime_operator_spectra.py": {"iv_enclose_zero"},
        "12_computer_certificates/cert_06_krein_ghost_elimination.py": {"iv_enclose_zero"},
    }
    for rel, allowed in cert_targets.items():
        fpath = RESEARCH_DIR / rel
        tree = ast.parse(fpath.read_text(), filename=str(fpath))
        docs = _extract_docstring_nodes(tree)
        fn_nodes = {n.name: n for n in tree.body if isinstance(n, ast.FunctionDef)}
        unexp: Dict[str, Any] = {}
        doc_hits: Dict[str, Any] = {}
        for fn_name, fn_node in fn_nodes.items():
            h = _scan_node_for_forbidden(fn_node, docs)
            if h:
                if fn_name in allowed:
                    doc_hits[fn_name] = h
                else:
                    unexp[fn_name] = h
        # Top-level: note cert_06 imports find_l_zeros & xi_chi_mp at line 40 (unused find_l_zeros)
        top_imports = []
        for stmt in tree.body:
            if not isinstance(stmt, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
                top_imports.extend(_scan_node_for_forbidden(stmt, docs))
        # Some released certificates import validation helpers at module scope.
        # Calls, attributes and path literals evaluated there still count.
        top_uses = [hit for hit in top_imports if hit["kind"] not in {"import", "import_from"}]
        c_ok = not unexp and not top_uses
        if not c_ok:
            all_passed = False
        cert_reports[rel] = {
            "passed": c_ok,
            "top_level_hits": top_imports,
            "top_level_executable_hits": top_uses,
            "unexpected_function_hits": unexp,
            "posthoc_zero_enclosure_hits": doc_hits,
        }

    return {
        "passed": all_passed,
        "conventions_prime_helpers_leaks": conv_leaks,
        "primary_operator_constructors": file_reports,
        "prime_certificate_scripts": cert_reports,
    }


# =============================================================================
# PILLAR 2: INDEPENDENT 50-DIGIT MATHEMATICAL & ALGEBRAIC SPOT-CHECKS
# (ZERO IMPORTS FROM ANY WORKSPACE MODULE — RE-IMPLEMENTED FROM SCRATCH)
# =============================================================================

def _indep_chi(cname: str, n: int) -> mp.mpc:
    """Pure from-scratch Dirichlet character evaluation at active mp.dps."""
    if cname == "zeta":
        return mp.mpc(1)
    if cname == "chi_m4":
        r = n % 4
        if r == 1:
            return mp.mpc(1)
        if r == 3:
            return mp.mpc(-1)
        return mp.mpc(0)
    if cname == "chi_5_real":
        r = n % 5
        return {0: mp.mpc(0), 1: mp.mpc(1), 2: mp.mpc(-1), 3: mp.mpc(-1), 4: mp.mpc(1)}[r]
    if cname == "chi_5_1":
        r = n % 5
        return {0: mp.mpc(0), 1: mp.mpc(1), 2: mp.mpc(0, 1), 3: mp.mpc(0, -1), 4: mp.mpc(-1)}[r]
    if cname == "chi_5_1_bar":
        r = n % 5
        return {0: mp.mpc(0), 1: mp.mpc(1), 2: mp.mpc(0, -1), 3: mp.mpc(0, 1), 4: mp.mpc(-1)}[r]
    if cname == "chi_7_1":
        r = n % 7
        if r == 0:
            return mp.mpc(0)
        exp_map = {1: 0, 3: 1, 2: 2, 6: 0, 4: 1, 5: 2}
        return mp.exp(2j * mp.pi * exp_map[r] / 3)
    if cname == "chi_7_1_bar":
        return mp.conj(_indep_chi("chi_7_1", n))
    raise ValueError(f"Unknown character {cname}")


def _indep_meta(cname: str) -> Tuple[int, int]:
    """Return (conductor q, parity a)."""
    return {
        "zeta": (1, 0),
        "chi_m4": (4, 1),
        "chi_5_real": (5, 0),
        "chi_5_1": (5, 1),
        "chi_5_1_bar": (5, 1),
        "chi_7_1": (7, 0),
        "chi_7_1_bar": (7, 0),
    }[cname]


def _indep_dirichlet_L(cname: str, s: mp.mpc, deriv: int = 0) -> mp.mpc:
    """From-scratch Hurwitz zeta representation of L(s, chi) and its s-derivative."""
    q, _ = _indep_meta(cname)
    s = mp.mpc(s)
    if q == 1:
        return mp.zeta(s, derivative=deriv)
    q_mp = mp.mpf(q)
    S0 = mp.mpc(0)
    S1 = mp.mpc(0)
    for r in range(1, q):
        c = _indep_chi(cname, r)
        if c != 0:
            alpha = mp.mpf(r) / q_mp
            S0 += c * mp.zeta(s, alpha)
            if deriv >= 1:
                S1 += c * mp.zeta(s, alpha, derivative=1)
    qf = q_mp ** (-s)
    if deriv == 0:
        return qf * S0
    if deriv == 1:
        return qf * (S1 - mp.log(q_mp) * S0)
    raise ValueError("deriv > 1 not needed")


def _indep_Lambda(cname: str, s: mp.mpc, deriv: int = 0) -> mp.mpc:
    """From-scratch completed L-function Lambda(s, chi) and derivative."""
    q, a = _indep_meta(cname)
    s = mp.mpc(s)
    if q == 1:
        w = s / 2 + 1
        F = (s - 1) * (mp.pi ** (-s / 2)) * mp.gamma(w)
        L0 = mp.zeta(s)
        if deriv == 0:
            return F * L0
        g1 = 1 / (s - 1) - mp.mpf("0.5") * mp.log(mp.pi) + mp.mpf("0.5") * mp.digamma(w)
        return F * (g1 * L0 + mp.zeta(s, derivative=1))
    w = (s + a) / 2
    q_mp = mp.mpf(q)
    F = ((q_mp / mp.pi) ** w) * mp.gamma(w)
    L0 = _indep_dirichlet_L(cname, s, deriv=0)
    if deriv == 0:
        return F * L0
    g1 = mp.mpf("0.5") * mp.log(q_mp / mp.pi) + mp.mpf("0.5") * mp.digamma(w)
    L1 = _indep_dirichlet_L(cname, s, deriv=1)
    return F * (g1 * L0 + L1)


def _indep_eps_inv_sqrt(cname: str) -> mp.mpc:
    """Compute eps(chi)^{-1/2} with branch chosen so Re(xi_chi(0)) > 0."""
    q, a = _indep_meta(cname)
    if q == 1:
        return mp.mpc(1)
    tau = sum(_indep_chi(cname, r) * mp.exp(2j * mp.pi * r / q) for r in range(1, q))
    eps = tau / ((mp.mpc(0, 1) ** a) * mp.sqrt(q))
    u = 1 / mp.sqrt(eps)
    v0 = u * _indep_Lambda(cname, mp.mpf("0.5"), deriv=0)
    if abs(v0) > mp.mpf("1e-30") and mp.re(v0) < 0:
        u = -u
    return u


def _indep_xi_and_deriv(cname: str, z: mp.mpc) -> Tuple[mp.mpc, mp.mpc]:
    """From-scratch xi_chi(z) and xi'_chi(z) with s = 1/2 + i*z."""
    z = mp.mpc(z)
    u = _indep_eps_inv_sqrt(cname)
    s = mp.mpf("0.5") + 1j * z
    L0 = _indep_Lambda(cname, s, deriv=0)
    L1 = _indep_Lambda(cname, s, deriv=1)
    return u * L0, 1j * u * L1


def _indep_primes_and_powers(n_max: int) -> List[Tuple[int, int]]:
    """From-scratch sieve returning (p^r, p) for 2 <= p^r <= n_max."""
    is_p = [True] * (n_max + 1)
    is_p[0] = is_p[1] = False
    for i in range(2, int(math.isqrt(n_max)) + 1):
        if is_p[i]:
            for m in range(i * i, n_max + 1, i):
                is_p[m] = False
    out: List[Tuple[int, int]] = []
    for p in range(2, n_max + 1):
        if is_p[p]:
            pk = p
            while pk <= n_max:
                out.append((pk, p))
                pk *= p
    out.sort()
    return out


def _indep_leggauss(n: int) -> Tuple[List[mp.mpf], List[mp.mpf]]:
    """From-scratch Gauss-Legendre nodes/weights on [-1, 1] at active mp.dps."""
    tol = mp.mpf(10) ** (-(mp.mp.dps - 4))
    xs: List[mp.mpf] = []
    ws: List[mp.mpf] = []
    for k in range(1, (n + 1) // 2 + 1):
        x = mp.cos(mp.pi * (k - mp.mpf("0.25")) / (n + mp.mpf("0.5")))
        for _ in range(18):
            p0, p1 = mp.mpf(1), x
            for j in range(1, n):
                p0, p1 = p1, ((2 * j + 1) * x * p1 - j * p0) / (j + 1)
            dp = n * (x * p1 - p0) / (x * x - 1)
            dx = p1 / dp
            x -= dx
            if abs(dx) < tol:
                break
        p0, p1 = mp.mpf(1), x
        for j in range(1, n):
            p0, p1 = p1, ((2 * j + 1) * x * p1 - j * p0) / (j + 1)
        dp = n * (x * p1 - p0) / (x * x - 1)
        w = 2 / ((1 - x * x) * dp * dp)
        xs.append(-x)
        ws.append(w)
        if 2 * k <= n:
            xs.append(x)
            ws.append(w)
    pairs = sorted(zip(xs, ws), key=lambda pr: pr[0])
    return [pr[0] for pr in pairs], [pr[1] for pr in pairs]


def run_pillar_2_independent_math() -> Dict[str, Any]:
    """Run all six independent 55-digit mathematical & algebraic spot-checks."""
    mp.mp.dps = 55

    # -------------------------------------------------------------------------
    # 2a. Reality max|Im xi_chi(x)| < 1e-50 and genuine asymmetry for complex chi
    # -------------------------------------------------------------------------
    real_pts = [mp.mpf(s) for s in ("-7.3", "-1.7", "0.4", "4.2", "11.7")]
    check_2a: Dict[str, Any] = {}
    ok_2a = True
    for cname in ("zeta", "chi_m4", "chi_5_1", "chi_7_1"):
        max_im = max(abs(mp.im(_indep_xi_and_deriv(cname, x)[0])) for x in real_pts)
        if max_im >= mp.mpf("1e-50"):
            ok_2a = False
        rec: Dict[str, Any] = {"max_abs_im_xi": float(max_im), "reality_below_1e50": bool(max_im < mp.mpf("1e-50"))}
        if cname in ("chi_5_1", "chi_7_1"):
            bar_name = cname + "_bar"
            asym_diffs = []
            rel_asym_diffs = []
            refl_errs = []
            for x in real_pts:
                xi_p = _indep_xi_and_deriv(cname, x)[0]
                xi_m = _indep_xi_and_deriv(cname, -x)[0]
                xi_bar_p = _indep_xi_and_deriv(bar_name, x)[0]
                diff_pm = abs(xi_m - xi_p)
                asym_diffs.append(diff_pm)
                rel_asym_diffs.append(diff_pm / (abs(xi_p) + abs(xi_m)))
                refl_errs.append(abs(xi_m - xi_bar_p))
            min_asym = min(asym_diffs)
            max_asym = max(asym_diffs)
            min_rel_asym = min(rel_asym_diffs)
            max_refl = max(refl_errs)
            if not (min_asym > mp.mpf("1e-6") and max_asym > mp.mpf("0.1") and min_rel_asym > mp.mpf("0.01") and max_refl < mp.mpf("1e-50")):
                ok_2a = False
            rec["min_abs_xi_minus_x_minus_xi_x"] = float(min_asym)
            rec["max_abs_xi_minus_x_minus_xi_x"] = float(max_asym)
            rec["min_relative_asymmetry"] = float(min_rel_asym)
            rec["max_xi_neg_vs_conj_chi_err"] = float(max_refl)
            rec["genuine_asymmetry_verified"] = bool(min_asym > mp.mpf("1e-6") and min_rel_asym > mp.mpf("0.01"))
        check_2a[cname] = rec

    # -------------------------------------------------------------------------
    # 2b. Strict Hermite-Biehler inequality |E_chi(z)|^2 - |E_chi^#(z)|^2 > 0
    # -------------------------------------------------------------------------
    cplus_pts = [mp.mpc("-5.5", "0.2"), mp.mpc("-1.2", "0.5"), mp.mpc("0.3", "1.0"), mp.mpc("4.8", "0.3"), mp.mpc("12.1", "0.8")]
    check_2b: Dict[str, Any] = {}
    ok_2b = True
    for cname in ("zeta", "chi_m4", "chi_5_1", "chi_7_1"):
        margins = []
        id_errs = []
        for z in cplus_pts:
            xi_z, xip_z = _indep_xi_and_deriv(cname, z)
            xi_cz, xip_cz = _indep_xi_and_deriv(cname, mp.conj(z))
            E_z = xi_z + 1j * xip_z
            E_sharp_z = mp.conj(xi_cz + 1j * xip_cz)
            hb = abs(E_z) ** 2 - abs(E_sharp_z) ** 2
            hb_alg = -4 * (abs(xi_z) ** 2) * mp.im(xip_z / xi_z)
            margins.append(hb)
            id_errs.append(abs(hb - hb_alg))
        min_hb = min(margins)
        max_id = max(id_errs)
        if not (min_hb > 0 and max_id < mp.mpf("1e-50")):
            ok_2b = False
        check_2b[cname] = {
            "min_hb_margin": float(min_hb),
            "strictly_positive": bool(min_hb > 0),
            "max_hb_identity_err": float(max_id),
        }

    # -------------------------------------------------------------------------
    # 2c. Fresh Prime-Only 6x6 Weil Gram (G, A) on C^2_c Raised-Cosine Basis
    # -------------------------------------------------------------------------
    T_supp = mp.mpf("5.0")
    half_T = T_supp / 2
    alpha_rc = mp.pi / T_supp
    modes_r = [(-3, mp.mpf("0.125")), (-1, mp.mpf("0.375")), (1, mp.mpf("0.375")), (3, mp.mpf("0.125"))]
    omegas = [mp.mpf(str(w)) for w in (-15, -7, -4, 4, 7, 15)]
    N_b = len(omegas)

    def conv_rc(x: mp.mpf) -> Tuple[List[List[mp.mpc]], List[List[mp.mpc]]]:
        a0, b0 = -half_T + x, half_T
        C = [[mp.mpc(0)] * N_b for _ in range(N_b)]
        D = [[mp.mpc(0)] * N_b for _ in range(N_b)]
        if b0 <= a0:
            return C, D
        L = b0 - a0
        mid = (a0 + b0) / 2
        for j in range(N_b):
            oj = omegas[j]
            for k in range(N_b):
                ok = omegas[k]
                cj = mp.mpc(0)
                dj = mp.mpc(0)
                for r1, w1 in modes_r:
                    k1 = r1 * alpha_rc - oj
                    for r2, w2 in modes_r:
                        k2 = r2 * alpha_rc - ok
                        K = k1 - k2
                        arg = K * L / 2
                        if abs(arg) < mp.mpf("1e-25"):
                            sinc = 1 - (arg * arg) / 6 + (arg ** 4) / 120
                        else:
                            sinc = mp.sin(arg) / arg
                        term = (w1 * w2) * L * sinc * mp.exp(1j * (k2 * x + K * mid))
                        cj += term
                        dj += (1j * k1) * term
                C[j][k] = cj
                D[j][k] = dj
        return C, D

    xg_a, wg_a = _indep_leggauss(32)
    breaks = [mp.mpf(0), mp.mpf("0.01"), mp.mpf("0.1"), mp.mpf("0.5"), mp.mpf("2.0"), T_supp]
    yq_a: List[mp.mpf] = []
    wq_a: List[mp.mpf] = []
    for a0, b0 in zip(breaks[:-1], breaks[1:]):
        m_i, r_i = (a0 + b0) / 2, (b0 - a0) / 2
        for xi, wi in zip(xg_a, wg_a):
            yq_a.append(m_i + r_i * xi)
            wq_a.append(r_i * wi)

    C0_rc, D0_rc = conv_rc(mp.mpf(0))
    Ca_rc, Da_rc = zip(*[conv_rc(y) for y in yq_a])
    vm_148 = _indep_primes_and_powers(148)
    assert vm_148[-1][0] <= 148
    Cp_rc, Dp_rc = zip(*[conv_rc(mp.log(n)) for n, _ in vm_148])

    check_2c: Dict[str, Any] = {}
    ok_2c = True
    gram_matrices_for_2d: Dict[str, Tuple[mp.matrix, mp.matrix]] = {}
    for cname in ("zeta", "chi_5_1"):
        q, a_par = _indep_meta(cname)
        pref = mp.log(mp.mpf(q) / mp.pi) + mp.gammainc(0, 2 * T_supp)
        G_raw = [[C0_rc[j][k] * pref for k in range(N_b)] for j in range(N_b)]
        A_raw = [[1j * D0_rc[j][k] * pref for k in range(N_b)] for j in range(N_b)]
        for y, w, Cy, Dy in zip(yq_a, wq_a, Ca_rc, Da_rc):
            k1 = w * mp.exp(-2 * y) / y
            k2 = w * mp.exp(-(mp.mpf("0.5") + a_par) * y) / (-mp.expm1(-2 * y))
            kp = w * 2 * mp.cosh(y / 2) if q == 1 else mp.mpf(0)
            for j in range(N_b):
                for k in range(N_b):
                    ce = Cy[j][k] + mp.conj(Cy[k][j])
                    de = Dy[j][k] - mp.conj(Dy[k][j])
                    G_raw[j][k] += k1 * C0_rc[j][k] - k2 * ce + kp * ce
                    A_raw[j][k] += 1j * (k1 * D0_rc[j][k] - k2 * de + kp * de)
        for (n, p), Cn, Dn in zip(vm_148, Cp_rc, Dp_rc):
            c = _indep_chi(cname, n)
            if c == 0:
                continue
            wt = mp.log(p) / mp.sqrt(n)
            cc = mp.conj(c)
            for j in range(N_b):
                for k in range(N_b):
                    G_raw[j][k] -= wt * (c * Cn[j][k] + cc * mp.conj(Cn[k][j]))
                    A_raw[j][k] -= wt * 1j * (c * Dn[j][k] - cc * mp.conj(Dn[k][j]))

        Gm = mp.matrix(G_raw)
        Am = mp.matrix(A_raw)
        herm_G = max(sum(abs(Gm[i, j] - mp.conj(Gm[j, i])) for j in range(N_b)) for i in range(N_b))
        herm_A = max(sum(abs(Am[i, j] - mp.conj(Am[j, i])) for j in range(N_b)) for i in range(N_b))
        Gs = mp.mpf("0.5") * (Gm + Gm.H)
        As = mp.mpf("0.5") * (Am + Am.H)
        gram_matrices_for_2d[cname] = (Gm, Am)

        eigs_G = sorted([mp.re(v) for v in mp.eighe(Gs, eigvals_only=True)])
        kappa_minus = sum(1 for v in eigs_G if v <= 0)
        L_c = mp.cholesky(Gs, tol=mp.mpf("1e-50"))
        Linv = L_c ** (-1)
        H_m = mp.mpf("0.5") * (Linv * As * Linv.H + (Linv * As * Linv.H).H)
        eigs_H = sorted([float(mp.re(v)) for v in mp.eighe(H_m, eigvals_only=True)])
        pos_e = [v for v in eigs_H if v > 0]
        neg_e = [v for v in reversed(eigs_H) if v < 0]

        if not (herm_G < mp.mpf("1e-50") and herm_A < mp.mpf("1e-50") and kappa_minus == 0 and eigs_G[0] > 0):
            ok_2c = False
        if cname == "zeta":
            if abs(pos_e[0] - 14.1347251417) > 1e-4 or abs(pos_e[0] + neg_e[0]) > 1e-12:
                ok_2c = False
        else:
            if abs(pos_e[0] - 6.183578195) > 1e-4 or abs(neg_e[0] - (-4.132903705)) > 1e-4:
                ok_2c = False

        check_2c[cname] = {
            "T_supp": 5.0,
            "prime_power_cutoff": 148,
            "num_prime_powers": len(vm_148),
            "hermiticity_G_linf": float(herm_G),
            "hermiticity_A_linf": float(herm_A),
            "lambda_min_G": float(eigs_G[0]),
            "kappa_minus": kappa_minus,
            "eigenvalues_H": [round(v, 8) for v in eigs_H],
            "lowest_pos": pos_e[0],
            "lowest_neg": neg_e[0],
        }

    # -------------------------------------------------------------------------
    # 2d. Krein-Symmetry Identity & Negative Odd Wavepacket Norm at T=7.5, d0=0.20
    # -------------------------------------------------------------------------
    T_wp = mp.mpf("7.5")
    d0_wp = mp.mpf("0.20")
    alpha_wp = T_wp * d0_wp  # 1.5
    I_quad = mp.quad(lambda u: 2 * u * ((1 - 4 * u * u) ** 4) * mp.sinh(alpha_wp * u), [0, mp.mpf("0.5")])
    I_series = mp.mpf(0)
    apow = alpha_wp
    fact = mp.mpf(1)
    for k in range(40):
        if k > 0:
            apow *= alpha_wp * alpha_wp
            fact *= (2 * k) * (2 * k + 1)
        denom = mp.mpf(1)
        for j in range(5):
            denom *= (mp.mpf(k) + mp.mpf("1.5") + j)
        I_series += (apow / fact) * (mp.mpf(2) ** (-(2 * k + 3))) * (mp.mpf(24) / denom)
    I_diff = abs(I_quad - I_series)
    pair_norm = -2 * (I_series ** 2)

    # Check Fourier transform of h_T(x) = (1/T) * phi_odd(x/T) * exp(-i*gamma0*x) at z_+-, gamma0=17.5
    gamma0_wp = mp.mpf("17.5")
    zp_wp = gamma0_wp + 1j * d0_wp
    zm_wp = gamma0_wp - 1j * d0_wp
    hhat_zp = mp.quad(lambda u: u * ((1 - 4 * u * u) ** 4) * mp.exp(1j * T_wp * (zp_wp - gamma0_wp) * u), [mp.mpf("-0.5"), mp.mpf("0.5")])
    hhat_zm = mp.quad(lambda u: u * ((1 - 4 * u * u) ** 4) * mp.exp(1j * T_wp * (zm_wp - gamma0_wp) * u), [mp.mpf("-0.5"), mp.mpf("0.5")])
    pair_from_hhat = mp.re(hhat_zp * mp.conj(hhat_zm) + hhat_zm * mp.conj(hhat_zp))
    pair_match_err = abs(pair_from_hhat - pair_norm)

    # Also compute true prime-only [h_T, h_T]_true from scratch at T=7.5 (primes <= 1808)
    # Using exact Beta/polynomial auto-convolution of phi_odd:
    # (phi_odd * phi_odd^*)(u) for u in [0, 1] is int_{-1/2 + u}^{1/2} phi_odd(v)*phi_odd(v-u) dv.
    xg_odd, wg_odd = _indep_leggauss(24)
    def h_auto_wp(x: mp.mpf, g0: mp.mpf) -> mp.mpc:
        ax = abs(x)
        if ax >= T_wp:
            return mp.mpc(0)
        u = ax / T_wp
        a_i, b_i = -mp.mpf("0.5") + u, mp.mpf("0.5")
        mid_i, rad_i = (a_i + b_i) / 2, (b_i - a_i) / 2
        acc = mp.mpf(0)
        for xi, wi in zip(xg_odd, wg_odd):
            v = mid_i + rad_i * xi
            v2 = v - u
            acc += rad_i * wi * (v * ((1 - 4 * v * v) ** 4)) * (v2 * ((1 - 4 * v2 * v2) ** 4))
        return (acc / T_wp) * mp.exp(-1j * g0 * x)

    # Precompute convolution values for x=0, archimedean nodes, and prime powers <= 1808 (real radial part)
    xg_a75, wg_a75 = _indep_leggauss(24)
    breaks_75 = [mp.mpf(0), mp.mpf("0.01"), mp.mpf("0.1"), mp.mpf("0.5"), mp.mpf("2.0"), mp.mpf("4.5"), T_wp]
    yq_75: List[mp.mpf] = []
    wq_75: List[mp.mpf] = []
    for a0, b0 in zip(breaks_75[:-1], breaks_75[1:]):
        m_i, r_i = (a0 + b0) / 2, (b0 - a0) / 2
        for xi, wi in zip(xg_a75, wg_a75):
            yq_75.append(m_i + r_i * xi)
            wq_75.append(r_i * wi)

    def rad_conv_odd(x: mp.mpf) -> mp.mpf:
        u = abs(x) / T_wp
        if u >= 1:
            return mp.mpf(0)
        a_i, b_i = -mp.mpf("0.5") + u, mp.mpf("0.5")
        mid_i, rad_i = (a_i + b_i) / 2, (b_i - a_i) / 2
        acc = mp.mpf(0)
        for xi, wi in zip(xg_odd, wg_odd):
            v = mid_i + rad_i * xi
            v2 = v - u
            acc += rad_i * wi * (v * ((1 - 4 * v * v) ** 4)) * (v2 * ((1 - 4 * v2 * v2) ** 4))
        return acc / T_wp

    r0_odd = rad_conv_odd(mp.mpf(0))
    ra_odd = [rad_conv_odd(y) for y in yq_75]
    vm_1808 = _indep_primes_and_powers(int(math.floor(math.exp(7.5))))
    rp_odd = [(n, mp.log(p) / mp.sqrt(n), mp.log(n), rad_conv_odd(mp.log(n))) for n, p in vm_1808]
    tail_75 = mp.gammainc(0, 2 * T_wp)

    wp_char_checks: Dict[str, Any] = {}
    ok_2d = bool(I_diff < mp.mpf("1e-52") and pair_match_err < mp.mpf("1e-52") and pair_norm < 0)
    for cname, g0_str in (("zeta", "17.5"), ("chi_m4", "2.5"), ("chi_5_1", "1.0")):
        q, a_par = _indep_meta(cname)
        g0 = mp.mpf(g0_str)
        val = r0_odd * (mp.log(mp.mpf(q) / mp.pi) + tail_75)
        for y, w, ry in zip(yq_75, wq_75, ra_odd):
            t1 = r0_odd * mp.exp(-2 * y) / y
            t2 = (2 * ry * mp.cos(g0 * y)) * mp.exp(-(mp.mpf("0.5") + a_par) * y) / (-mp.expm1(-2 * y))
            tp = (2 * ry * mp.cos(g0 * y)) * 2 * mp.cosh(y / 2) if q == 1 else mp.mpf(0)
            val += w * (t1 - t2 + tp)
        for n, wt, ln, rn in rp_odd:
            c = _indep_chi(cname, n)
            if c != 0:
                val -= 2 * wt * rn * mp.re(c * mp.exp(-1j * g0 * ln))
        h_true = mp.re(val)
        h_pert = h_true + pair_norm
        if not (h_true > 0 and h_pert < 0):
            ok_2d = False
        wp_char_checks[cname] = {
            "gamma0": float(g0),
            "h_true_T7p5": float(h_true),
            "h_pert_T7p5_d0_0p20": float(h_pert),
            "h_pert_strictly_negative": bool(h_pert < 0),
        }

    check_2d = {
        "T": 7.5,
        "delta0": 0.20,
        "I_T_delta0": mp.nstr(I_series, 30),
        "I_quad_vs_series_diff": float(I_diff),
        "hhat_zp_plus_pair_match_err": float(pair_match_err),
        "pair_norm_minus_2_I2": mp.nstr(pair_norm, 30),
        "pair_norm_strictly_negative": bool(pair_norm < 0),
        "krein_matrix_symmetry_A_linf_zeta": float(check_2c["zeta"]["hermiticity_A_linf"]),
        "krein_matrix_symmetry_A_linf_chi_5_1": float(check_2c["chi_5_1"]["hermiticity_A_linf"]),
        "prime_only_wavepackets": wp_char_checks,
    }

    # -------------------------------------------------------------------------
    # 2e. SL_2(R) Iwasawa + SO(2) Gauge Transformation & Witten SUSY
    # -------------------------------------------------------------------------
    def a_curve(s: mp.mpf) -> mp.mpf:
        return mp.exp(mp.mpf("0.3") * mp.sin(mp.mpf("1.7") * s)) + mp.mpf("0.2") * s

    def b_curve(s: mp.mpf) -> mp.mpf:
        return mp.mpf("0.4") * mp.sin(mp.mpf("2.1") * s) * (1 - mp.exp(-2 * s))

    J = mp.matrix([[0, -1], [1, 0]])
    s_test_pts = [mp.mpf("0.15"), mp.mpf("0.7"), mp.mpf("1.4")]
    max_sl2_err = mp.mpf(0)
    max_gauge_err = mp.mpf(0)
    max_ode_equiv_err = mp.mpf(0)
    z_ode = mp.mpc("6.2", "0.3")

    for s in s_test_pts:
        a_v = a_curve(s)
        b_v = b_curve(s)
        da_v = mp.diff(a_curve, s)
        db_v = mp.diff(b_curve, s)
        M_tilde = mp.matrix([[a_v * a_v, b_v], [b_v, (1 + b_v * b_v) / (a_v * a_v)]])
        R = mp.matrix([[a_v, b_v / a_v], [0, 1 / a_v]])
        Rp = mp.matrix([[da_v, (db_v * a_v - b_v * da_v) / (a_v * a_v)], [0, -da_v / (a_v * a_v)]])

        err_rtr = mp.mnorm(R.T * R - M_tilde)
        err_symp = mp.mnorm((R.T) ** (-1) * J * (R ** (-1)) - J)
        err_det = abs(mp.det(R) - 1)
        max_sl2_err = max(max_sl2_err, err_rtr, err_symp, err_det)

        V0 = J * Rp * (R ** (-1))
        th = mp.quad(lambda u: mp.mpf("0.5") * (mp.diff(b_curve, u) - 2 * b_curve(u) * mp.diff(a_curve, u) / a_curve(u)), [0, s])
        thp = mp.mpf("0.5") * (db_v - 2 * b_v * da_v / a_v)
        U_rot = mp.matrix([[mp.cos(th), -mp.sin(th)], [mp.sin(th), mp.cos(th)]])
        V_chi = U_rot * (V0 - mp.mpf("0.5") * (V0[0, 0] + V0[1, 1]) * mp.eye(2)) * U_rot.T
        max_gauge_err = max(max_gauge_err, abs(V_chi[0, 0] + V_chi[1, 1]), mp.mnorm(V_chi - V_chi.T))

        # Verify differential equivalence on vector y(s) = [1 + 0.2j, -0.5 + 0.1j]^T:
        # J y'(s) = -z_ode * M_tilde * y(s)  <=>  y'(s) = z_ode * J * M_tilde * y(s)
        y_vec = mp.matrix([[mp.mpc("1.0", "0.2")], [mp.mpc("-0.5", "0.1")]])
        yp_vec = z_ode * J * M_tilde * y_vec
        # Under Psi = U_rot * R * y, Psi' = U_rot' R y + U_rot R' y + U_rot R y'
        # with U_rot' = thp * J * U_rot, verify -J Psi' + V_chi Psi == z_ode * Psi
        Psi = U_rot * R * y_vec
        Psi_p = thp * J * U_rot * R * y_vec + U_rot * Rp * y_vec + U_rot * R * yp_vec
        lhs_dirac = -J * Psi_p + V_chi * Psi
        rhs_dirac = z_ode * Psi
        max_ode_equiv_err = max(max_ode_equiv_err, mp.mnorm(lhs_dirac - rhs_dirac))

    # Witten SUSY factorization when b == 0
    s_susy = mp.mpf("0.85")
    def psi1(s: mp.mpf) -> mp.mpf:
        return mp.sin(mp.mpf("2.3") * s) * mp.exp(-mp.mpf("0.4") * s)

    def psi2(s: mp.mpf) -> mp.mpf:
        return mp.cos(mp.mpf("1.7") * s) * mp.exp(-mp.mpf("0.3") * s)

    def H_dirac_real(s: mp.mpf) -> mp.matrix:
        w = mp.diff(a_curve, s) / a_curve(s)
        p1, p2 = psi1(s), psi2(s)
        dp1, dp2 = mp.diff(psi1, s), mp.diff(psi2, s)
        return mp.matrix([[dp2 + w * p2], [-dp1 + w * p1]])

    H1 = H_dirac_real(s_susy)
    dH1_0 = mp.diff(lambda u: H_dirac_real(u)[0, 0], s_susy)
    dH1_1 = mp.diff(lambda u: H_dirac_real(u)[1, 0], s_susy)
    w0 = mp.diff(a_curve, s_susy) / a_curve(s_susy)
    wp0 = mp.diff(lambda u: mp.diff(a_curve, u) / a_curve(u), s_susy)
    H2_Psi = mp.matrix([[dH1_1 + w0 * H1[1, 0]], [-dH1_0 + w0 * H1[0, 0]]])
    SUSY_Psi = mp.matrix([
        [-mp.diff(psi1, s_susy, n=2) + (w0 * w0 + wp0) * psi1(s_susy)],
        [-mp.diff(psi2, s_susy, n=2) + (w0 * w0 - wp0) * psi2(s_susy)],
    ])
    susy_err = mp.mnorm(H2_Psi - SUSY_Psi)

    ok_2e = bool(max(max_sl2_err, max_gauge_err, max_ode_equiv_err, susy_err) < mp.mpf("1e-50"))
    check_2e = {
        "max_sl2_RTR_symplectic_det_err": float(max_sl2_err),
        "max_V_chi_trace_sym_err": float(max_gauge_err),
        "max_dirac_vs_canonical_ode_equiv_err": float(max_ode_equiv_err),
        "witten_susy_H2_factorization_err": float(susy_err),
    }

    # -------------------------------------------------------------------------
    # 2f. Q(zeta_5) Dedekind Factorization at s = 12 + 3i (Euler product vs Artin)
    # -------------------------------------------------------------------------
    s_ded = mp.mpc(12, 3)
    P_euler = 50000
    is_p = [True] * (P_euler + 1)
    is_p[0] = is_p[1] = False
    for i in range(2, int(math.isqrt(P_euler)) + 1):
        if is_p[i]:
            for m in range(i * i, P_euler + 1, i):
                is_p[m] = False

    zeta_Q5_euler = mp.mpc(1)
    for p in range(2, P_euler + 1):
        if not is_p[p]:
            continue
        r = p % 5
        if r == 0:
            f, g = 1, 1
        elif r == 1:
            f, g = 1, 4
        elif r == 4:
            f, g = 2, 2
        else:
            f, g = 4, 1
        zeta_Q5_euler *= (1 - mp.mpf(p) ** (-f * s_ded)) ** (-g)

    artin_prod = (
        _indep_dirichlet_L("zeta", s_ded)
        * _indep_dirichlet_L("chi_5_real", s_ded)
        * _indep_dirichlet_L("chi_5_1", s_ded)
        * _indep_dirichlet_L("chi_5_1_bar", s_ded)
    )
    rel_err_ded = abs(zeta_Q5_euler - artin_prod) / abs(artin_prod)
    ok_2f = bool(rel_err_ded < mp.mpf("1e-50"))
    check_2f = {
        "s": "12 + 3i",
        "euler_prime_cutoff": P_euler,
        "zeta_Qzeta5_euler": [mp.nstr(mp.re(zeta_Q5_euler), 52), mp.nstr(mp.im(zeta_Q5_euler), 52)],
        "artin_L_product": [mp.nstr(mp.re(artin_prod), 52), mp.nstr(mp.im(artin_prod), 52)],
        "rel_err": float(rel_err_ded),
    }

    all_ok = ok_2a and ok_2b and ok_2c and ok_2d and ok_2e and ok_2f
    return {
        "passed": all_ok,
        "dps": 55,
        "2a_reality_and_asymmetry": {"passed": ok_2a, "characters": check_2a},
        "2b_hermite_biehler_Cplus": {"passed": ok_2b, "characters": check_2b},
        "2c_independent_6x6_weil_gram": {"passed": ok_2c, "characters": check_2c},
        "2d_krein_symmetry_and_odd_wavepacket": {"passed": ok_2d, "details": check_2d},
        "2e_iwasawa_sl2_so2_witten_susy": {"passed": ok_2e, "details": check_2e},
        "2f_qzeta5_dedekind_factorization": {"passed": ok_2f, "details": check_2f},
    }


# =============================================================================
# PILLAR 3: CERTIFICATES & MODULE JSON CROSS-AUDIT
# =============================================================================

def _scan_nan_inf(obj: Any, path: str = "") -> List[Tuple[str, str]]:
    bad: List[Tuple[str, str]] = []
    if isinstance(obj, float):
        if math.isnan(obj) or math.isinf(obj):
            bad.append((path, repr(obj)))
    elif isinstance(obj, dict):
        for k, v in obj.items():
            bad.extend(_scan_nan_inf(v, f"{path}.{k}" if path else str(k)))
    elif isinstance(obj, list):
        for i, v in enumerate(obj):
            bad.extend(_scan_nan_inf(v, f"{path}[{i}]"))
    return bad


def _load_json_strict_info(path: Path) -> Tuple[Any, bool, List[Tuple[str, str]]]:
    """Load JSON and report whether it passes strict RFC 8259 (no NaN/Infinity tokens)."""
    strict_ok = True
    def _reject(token: str) -> float:
        nonlocal strict_ok
        strict_ok = False
        return float(token)
    data = json.loads(path.read_text(encoding="utf-8"), parse_constant=_reject)
    nan_inf_paths = _scan_nan_inf(data)
    return data, strict_ok, nan_inf_paths


def _check_diagnostic_manifest(manifest, expected, sources):
    """Check v2 run state, record identities, and source freshness."""
    records = manifest.get("certificates", {})
    state = manifest.get("run_status")
    completed = state == "completed"
    errors = []
    if (manifest.get("schema_version") != 2 or manifest.get("certification_status") != "not_established"
            or manifest.get("all_passed") is not False or manifest.get("expected_certificates") != expected):
        errors.append("Invalid manifest header")
    if state not in {"not_run", "in_progress", "completed", "error"}:
        errors.append("Invalid run_status")
    if not isinstance(records, dict) or not set(records) <= set(expected):
        errors.append("Unexpected certificate keys or record shape")
        records = {}
    if state == "not_run":
        if records or manifest.get("run_id") is not None or manifest.get("source_sha256") != {}:
            errors.append("Unexpected evidence in an unrun manifest")
    elif not manifest.get("run_id") or manifest.get("source_sha256") != sources:
        errors.append("Missing run id or source hashes differ from this checkout")

    shapes = {
        "C1": ("cert_01_weil_cholesky", ("results", "summary")),
        "C2": ("cert_02_hermite_biehler", ("results", "summary")),
        "C3": ("C3_suzuki_simplicity", ("screw_function", "trace_power_simplicity")),
        "C4": ("C4_prime_operator_spectra", ("matrix_checks", "spectral_enclosures")),
        "C5": ("C5_landau_theta_barrier", ("theta_gram_chain", "landau_barriers")),
        "C6": ("C6_krein_ghost_elimination", ("krein_spaces", "lax_phillips_mellin")),
        "C7": ("C7_concrete_l2_dirac_gauge", ("symplectic_and_gauge", "witten_susy", "wkb_action")),
    }
    passed_records = True
    for cid, record in records.items():
        if not isinstance(record, dict):
            errors.append(f"{cid} record must be an object")
            passed_records = False
            continue
        outcome = record.get("status")
        passed_records = passed_records and outcome == "passed"
        if outcome in {"passed", "failed"}:
            name, sections = shapes[cid]
            diagnostic = record.get("diagnostic")
            if not isinstance(diagnostic, dict):
                errors.append(f"{cid} diagnostic must be an object")
                continue
            if diagnostic.get("certificate") != name or diagnostic.get("checks_passed") is not (outcome == "passed"):
                errors.append(f"{cid} diagnostic identity or pass flag disagrees with record")
            for section in sections:
                value = diagnostic.get(section)
                if not isinstance(value, (list, dict)) or not value:
                    errors.append(f"{cid} missing evidence in {section}")
            if cid in {"C1", "C2"} and (not isinstance(diagnostic.get("results"), (list, dict))
                                       or len(diagnostic["results"]) != 5):
                errors.append(f"{cid} requires five character cases")
        elif outcome != "error" or not record.get("error"):
            errors.append(f"{cid} invalid status or missing error detail")

    if completed and (set(records) != set(expected) or manifest.get("diagnostics_passed") is not passed_records):
        errors.append("Completed suite has missing members or an inconsistent pass flag")
    if state in {"not_run", "in_progress"} and manifest.get("diagnostics_passed") is not None:
        errors.append("Unfinished suite has a final verdict")
    status = "passed"
    if errors or state == "error" or (completed and not passed_records):
        status = "failed"
    elif not completed:
        status = "incomplete"
    return {"status": status, "run_status": state, "run_id": manifest.get("run_id"),
            "diagnostics_passed": manifest.get("diagnostics_passed"),
            "certification_status": manifest.get("certification_status"), "errors": errors}


def run_pillar_3_json_audit() -> Dict[str, Any]:
    """Audit certificates_summary.json (C1-C7) and all module JSON outputs (01-11, 15, 16)."""
    module_files = {
        **MODULE_OUTPUTS,
        "12_current": "12_computer_certificates/certificates_summary.json",
        "12_part_a": "12_computer_certificates/cert_partA.json",
        "12_part_b": "12_computer_certificates/cert_partB.json",
        "12_historical": "12_computer_certificates/historical/certificates_summary.json",
        "figure_cache": "13_figures/hp_figures_cache.json",
    }

    loaded: Dict[str, Any] = {}
    hygiene: Dict[str, Any] = {}
    unexpected_nan_inf: Dict[str, Any] = {}

    for key, rel in module_files.items():
        p = RESEARCH_DIR / rel
        if not p.exists():
            return {"passed": False, "error": f"Missing JSON file: {rel}"}
        data, strict_ok, bad_vals = _load_json_strict_info(p)
        loaded[key] = data
        hygiene[rel] = {
            "bytes": p.stat().st_size,
            "strict_rfc8259_json": strict_ok,
            "nan_inf_count": len(bad_vals),
            "nan_inf_paths": bad_vals[:10],
        }
        if bad_vals:
            unexpected_nan_inf[rel] = bad_vals

    # Replay the historical summary's assertions as artifact consistency checks.
    # A historical flag cannot supply an observation from the current diagnostics.
    cs = loaded["12_historical"]
    certs = cs["certificates"]
    c_checks = {
        "suite_all_passed": bool(cs.get("all_passed") is True),
        "iv_dps_ge_65": int(cs.get("iv_dps", 0)) >= 65,
        "guaranteed_digits_ge_50": int(cs.get("guaranteed_decimal_digits", 0)) >= 50,
        "all_C1_C7_present": all(f"C{i}" in certs for i in range(1, 8)),
        "each_C1_C7_passed": {f"C{i}": bool(certs[f"C{i}"].get("all_passed") is True) for i in range(1, 8)},
        "C1_spd_and_digits": bool(
            certs["C1"]["summary"]["all_certified_spd"]
            and certs["C1"]["summary"]["all_enclosures_ge_50_digits"]
            and certs["C1"]["summary"]["min_certified_digits_overall"] >= 50.0
        ),
        "C2_hb_and_digits": bool(
            certs["C2"]["summary"]["all_reality_enclose_zero"]
            and certs["C2"]["summary"]["all_hb_strictly_positive"]
            and certs["C2"]["summary"]["all_phi_prime_strictly_positive"]
            and certs["C2"]["summary"]["min_certified_digits_overall"] >= 50.0
        ),
        "C3_simplicity_windows_exceed_gamma1": all(
            v["certifies_gamma1_simple"] and v["prime_only_certifies_gamma1_simple"]
            for v in certs["C3"]["trace_power_simplicity"].values()
        ),
        "C4_kt_and_kb_contain_exact_zeros": all(
            r["exact_zero_contained_in_kb"] and r["exact_zero_contained_in_kt"]
            for r in certs["C4"]["spectral_enclosures"]
        ),
        "C5_theta_and_landau": bool(
            all(v["all_positive_definite"] for v in certs["C5"]["theta_gram_chain"]["characters"].values())
            and all(float(c["log_Y_star_width"]) < 1e-55 and float(c["probe_1p25_violation_ratio_lo"]) > 1.0 for c in certs["C5"]["landau_barriers"]["cases"])
        ),
        "C6_krein_ghost_elimination": all(
            v["true_kappa_minus"] == 0
            and all(g["h_pert_strictly_neg"] and g["pert_kappa_minus"] >= 1 for g in v["ghost_eliminations"])
            for v in certs["C6"]["krein_spaces"].values()
        ) and all(
            lp.get("zero_in_lhs_minus_rhs", False) if lp["mode"] == "off_line_identity"
            else lp.get("zero_in_inner_product", False)
            for lp in certs["C6"]["lax_phillips_mellin"]
        ),
        "C7_gauge_susy_wkb": bool(
            all(r["det_R_minus_1_contains_0"] and r["RTR_minus_Mtilde_contains_0"] and r["symplectic_identity_contains_0"]
                for r in certs["C7"]["symplectic_and_gauge"]["symplectic"])
            and all(r["anticomm_identity_holds"] for r in certs["C7"]["witten_susy"]["spinor_jet_checks"])
            and certs["C7"]["wkb_action"]["max_diff_width"] < 1e-60
        ),
    }

    # Audit every module 01-11, 15, 16 critical metrics
    ref_zeros = json.loads((RESEARCH_DIR / "00_shared_spec/reference_zeros_for_validation_only.json").read_text())["characters"]
    m_checks: Dict[str, Any] = {}

    # 01
    d01 = loaded["01"]
    m_checks["01"] = bool(
        d01["symbolic_identities"]["phi4_normalization"] == "1"
        and all(
            row["at_Y_probe_1p25_logY"]["violation_ratio_lower_over_upper"] > 1.0
            for ch in d01["landau_dichotomy"]["k_2"].values()
            for row in ch["grid"]
        )
    )
    # 02
    d02 = loaded["02"]
    m_checks["02"] = bool(
        all(v["all_m_positive_definite"] for v in d02["theta_gram_chain"]["characters"].values())
        and all(v["weil_gram_4x4_strictly_positive"] for v in d02["weil_positivity_arithmetic"]["characters"].values())
    )
    # 03
    d03 = loaded["03"]["summary_checks"]
    m_checks["03"] = bool(
        d03["all_hermiticity_G_below_1e14"]
        and d03["all_hermiticity_A_below_1e14"]
        and d03["all_strictly_positive_definite"]
        and d03["all_spectra_purely_real"]
    )
    # 04
    d04 = loaded["04"]["prime_only_phase"]
    sc04 = d04["numerical_self_checks"]
    m_checks["04"] = bool(
        sc04["vectorized_vs_mpmath_max_abs_diff"] < 1e-11
        and sc04["arch_xspace_vs_freq_hann_diff"] < 1e-10
        and sc04["dedekind_Qsqrt5_prime_additivity_max_diff"] < 1e-14
        and d04["synthetic_and_natural_multiplicity_tests"]["chi_m4_squared_extracted"]["max_inferred_multiplicity"] == 2
        and d04["synthetic_and_natural_multiplicity_tests"]["dedekind_S3_x3mxm1_extracted"]["max_inferred_multiplicity"] >= 2
    )
    # 05
    d05 = loaded["05"]["characters"]
    m_checks["05"] = all(
        v["max_imag_xi_jets_on_R"] < 1e-45
        and v["strict_hb_positive_everywhere"] is True
        and v["phase_summary"]["strictly_increasing_on_grid"] is True
        and float(v["global_minima_C_plus"]["min_hb_margin"]) > 0
        for v in d05.values()
    )
    # 06
    d06 = loaded["06"]["characters"]
    m_checks["06"] = all(
        v["kgl_reconstruction"]["max_prime_power_used"] <= 148
        and v["kgl_reconstruction"]["min_eig_I_plus_K"] > 0.99
        and v["kgl_reconstruction"]["hamiltonian_max_trace_err"] < 1e-12
        and v["scattering_and_transfer_verification"]["ode_vs_kgl_rel_err_richardson"] < 1e-6
        and v["scattering_and_transfer_verification"]["scattering_rel_err_rich"] < 1e-4
        and all(t["strictly_contractive_on_C_plus"] and t["unimodular_on_R"] for t in v["suzuki_inner_function_Theta"].values())
        for v in d06.values()
    )
    # 07
    d07 = loaded["07"]
    m_checks["07"] = all(
        v["max_err_first_3_zeros"] < 1e-12
        and v["certified_radius_W_tau_4.5"] > float(ref_zeros[c]["first_5_pos_zeros"][0])
        for c, v in d07["post_hoc_validation"].items()
    )
    # 08
    d08 = loaded["08"]
    m_checks["08"] = bool(
        m_all := (
            d08["qzeta5_spectral_splitting"]["xi_reflection_max_err"] < 1e-50
            and d08["qzeta5_spectral_splitting"]["max_pos_neg_pairing_err_first10"] < 1e-50
            and d08["ccm_spectral_triple_dlog"]["counterfactual_offline_zero_breakdown"]["num_negative_eigs_broken"] >= 1
        )
    )
    # 09
    d09 = loaded["09"]["characters"]
    def below(value, limit):
        return isinstance(value, (float, int)) and 0 <= value < limit

    m_checks["09"] = bool(d09) and all(
        v["trajectories"]["8.5"]["is_strictly_positive_definite"]
        and below(v["trajectories"]["8.5"]["posthoc_validation"]["lowest_pos_abs_err"], 1e-6)
        and below(v["trajectories"]["8.5"]["posthoc_validation"]["lowest_neg_abs_err"], 1e-5)
        for v in d09.values()
    )
    # 10
    d10 = loaded["10"]
    m_checks["10"] = bool(
        all(
            all(pt["rel_err"] < 1e-40 for pt in d10["spectral_determinant"][c]["test_points"])
            and d10["spectral_determinant"][c]["B_chi_vs_cauchy_diff"] < 1e-40
            for c in ("zeta", "chi_m4", "chi_5_1")
        )
        and d10["gue_spacing_stats"]["zeta_pos_200"]["ks_vs_GUE_wigner"]["pvalue"] > 0.05
        and d10["gue_spacing_stats"]["zeta_pos_200"]["ks_vs_Poisson"]["pvalue"] < 1e-10
    )
    # 11
    d11 = loaded["11"]
    m_checks["11"] = bool(
        d11["ramanujan_delta"]["tau_arithmetic_checks"]["first_12_exact_match"]
        and d11["ramanujan_delta"]["tau_arithmetic_checks"]["deligne_bound_holds"]
        and d11["ramanujan_delta"]["max_functional_equation_residual"] < 1e-50
        and d11["non_self_dual_gl3_checks"]["cuspidal_Sym2Delta_twist_chi_5_1"]["strictly_positive_definite"]
        and d11["non_self_dual_gl3_checks"]["mock_offline_counterexample"]["hb_and_weil_violated"]
    )
    # 15
    d15 = loaded["15"]
    m_checks["15"] = bool(
        d15["anti_circularity_enforced"] is True
        and all(
            d15["experiment_1_true_prime"]["cosine_tapered_legendre_mp50"][c]["T_7.5"]["kappa_minus"] == 0
            and d15["experiment_2_ghost_deformation"]["odd_wavepacket"][c]["delta0_sweep_T7p5"][-1]["is_negative"]
            for c in ("zeta", "chi_m4", "chi_5_1")
        )
    )
    # 16
    d16 = loaded["16"]
    m_checks["16"] = bool(
        d16["part_a_l2_dirac_and_susy"]["zeta"]["max_abs_v1"] == 0.0
        and d16["part_a_l2_dirac_and_susy"]["chi_m4"]["max_abs_v1"] == 0.0
        and d16["part_a_l2_dirac_and_susy"]["chi_5_1"]["max_abs_v1_pre_p2"] == 0.0
        and d16["part_a_l2_dirac_and_susy"]["chi_5_1"]["max_abs_v1_post_p2"] > 0.5
        and all(r["max_diff_inside_horizon_kgl"] < 1e-14 for r in d16["part_b_causal_locality"]["comparisons"])
        and d16["part_c_soliton_vs_alpoge"]["true_zeta_min_eig_at_L"] > 0.99
        and d16["part_d_semiclassical_confining"]["max_wkb_quad_err"] < 1e-12
    )

    certs_passed = all(v if not isinstance(v, dict) else all(v.values()) for v in c_checks.values())
    modules_passed = all(m_checks.values())
    no_unexpected_nan_inf = (len(unexpected_nan_inf) == 0)

    directory = RESEARCH_DIR / "12_computer_certificates"
    source_files = [*directory.glob("*.py"), RESEARCH_DIR / "00_shared_spec/conventions.py"]
    sources = {os.path.relpath(f, directory): hashlib.sha256(f.read_bytes()).hexdigest() for f in source_files}
    expected = [f"C{i}" for i in range(1, 8)]
    current = loaded["12_current"]
    current_manifests = {}
    for key, members in (("12_current", expected), ("12_part_a", expected[:2]), ("12_part_b", expected[2:])):
        manifest = loaded[key]
        report = _check_diagnostic_manifest(manifest, members, sources)
        if key != "12_current" and manifest.get("run_id"):
            same_run = manifest["run_id"] == current.get("run_id")
            report["same_run_as_full"] = same_run
            if same_run:
                subset = {cid: r for cid, r in current["certificates"].items() if cid in members}
                if manifest["certificates"] != subset:
                    report["errors"].append("Part disagrees with the same run's full records")
                    report["status"] = "failed"
        current_manifests[module_files[key]] = report

    states = {r["status"] for r in current_manifests.values()}
    status = "failed" if "failed" in states else "incomplete" if "incomplete" in states else "passed"

    if not (certs_passed and modules_passed and no_unexpected_nan_inf):
        status = "failed"

    return {
        "status": status,
        "passed": status == "passed",
        "current_manifest_status": current_manifests,
        "historical_summary_reported_metric_checks": c_checks,
        "module_critical_metric_checks": m_checks,
        "unexpected_nan_inf": unexpected_nan_inf,
        "json_hygiene_by_file": hygiene,
    }


# =============================================================================
# PILLAR 4: FIGURES & LATEX INTEGRITY CHECK
# =============================================================================

def run_pillar_4_figures_and_latex() -> Dict[str, Any]:
    """Check all 8 PDF/PNG figures in 13_figures/ and audit all .tex files."""
    expected_stems = [
        "fig0_why_rh_holds_krein_ghost_bifurcation",
        "fig1_alpoge_to_hp_functor",
        "fig2_prime_only_spectra_zeta_and_dirichlet",
        "fig3_hermite_biehler_and_de_branges_phase",
        "fig4_canonical_hamiltonian_and_screw_kernel",
        "fig5_fejer_weil_multiplicity_and_suzuki_simplicity",
        "fig6_dedekind_abelian_spectral_splitting",
        "fig_flagship_concrete_l2_dirac_potentials",
    ]
    fig_dir = RESEARCH_DIR / "13_figures"
    fig_status: Dict[str, Any] = {}
    figs_ok = True
    for stem in expected_stems:
        pdf_p = fig_dir / f"{stem}.pdf"
        png_p = fig_dir / f"{stem}.png"
        pdf_ok = pdf_p.exists() and pdf_p.stat().st_size > 10000 and pdf_p.read_bytes()[:5] == b"%PDF-"
        png_ok = png_p.exists() and png_p.stat().st_size > 10000 and png_p.read_bytes()[:8] == b"\x89PNG\r\n\x1a\n"
        if not (pdf_ok and png_ok):
            figs_ok = False
        fig_status[stem] = {
            "pdf_exists": pdf_p.exists(),
            "pdf_bytes": pdf_p.stat().st_size if pdf_p.exists() else 0,
            "pdf_valid_header": pdf_ok,
            "png_exists": png_p.exists(),
            "png_bytes": png_p.stat().st_size if png_p.exists() else 0,
            "png_valid_header": png_ok,
        }

    # The published set replays the historical dense cache plus these module tables.
    source_ids = ("01", "02", "04", "05", "06", "07", "08", "09", "10", "15", "16")
    figure_inputs = [MODULE_OUTPUTS[k] for k in source_ids] + ["13_figures/make_hp_figures.py"]
    expected_input_hashes = {name: hashlib.sha256((RESEARCH_DIR / name).read_bytes()).hexdigest()
                             for name in figure_inputs}
    expected_output_hashes = {}
    for stem in expected_stems:
        for ext in ("pdf", "png"):
            asset = fig_dir / f"{stem}.{ext}"
            if asset.is_file():
                expected_output_hashes[asset.name] = hashlib.sha256(asset.read_bytes()).hexdigest()
    manifest, strict_json, bad_values = _load_json_strict_info(fig_dir / "figure_inputs.json")
    provenance = {
        "strict_finite_json": strict_json and not bad_values,
        "release_cache_replayed": manifest.get("cache_mode") == "released",
        "cache_hash_matches": manifest.get("cache_sha256") ==
            hashlib.sha256((fig_dir / "hp_figures_cache.json").read_bytes()).hexdigest(),
        "input_hashes_match": manifest.get("input_sha256") == expected_input_hashes,
        "output_hashes_match": len(expected_output_hashes) == len(expected_stems) * 2
            and manifest.get("output_sha256") == expected_output_hashes,
    }
    figs_ok = figs_ok and all(provenance.values())

    # The manuscript has 15 module chapters plus its introduction and conclusion.
    chapters = sorted(RESEARCH_DIR.glob("*/section_*.tex"))
    module_ids = {f"{i:02}" for i in (*range(1, 13), 15, 16, 17)}
    chapter_ids = {p.parent.name.split("_", 1)[0] for p in chapters}
    expected_sections = chapters + [PAPER_DIR / "sections" / name
                                    for name in ("sec00_intro.tex", "sec13_conclusion.tex")]
    tex_files = [PAPER_DIR / "main.tex", *expected_sections]
    input_targets = []
    labels: Dict[str, List[str]] = {}
    refs: List[Tuple[str, str]] = []
    cites: List[Tuple[str, str]] = []
    bibkeys: Set[str] = set()
    macro_hygiene_violations: Dict[str, List[str]] = {}
    includegraphics_hits: List[Tuple[str, str]] = []
    hardcoded_section_refs: List[Dict[str, Any]] = []

    for tf in tex_files:
        rel = str(tf.relative_to(RESEARCH_DIR.parent))
        txt = tf.read_text(encoding="utf-8")
        # Strip LaTeX comments safely line-by-line
        clean_lines = []
        for idx_l, line in enumerate(txt.splitlines(), 1):
            m = re.match(r"^((?:\\.|[^%\\])*)", line)
            cl = m.group(1) if m else ""
            clean_lines.append(cl)
            if rel != "paper/main.tex":
                for tok in ("\\documentclass", "\\begin{document}", "\\usepackage", "\\newtheorem"):
                    if tok in cl:
                        macro_hygiene_violations.setdefault(rel, []).append(f"L{idx_l}: {tok}")
            for hm in re.finditer(r"\\includegraphics(?:\[[^\]]*\])?\{([^}]+)\}", cl):
                includegraphics_hits.append((rel, hm.group(1)))
            for sm in re.finditer(r"Section[s]?~?\d+", cl):
                hardcoded_section_refs.append({"file": rel, "line": idx_l, "match": sm.group(0)})
        clean = "\n".join(clean_lines)

        for m in re.finditer(r"\\label\{([^}]+)\}", clean):
            lbl = m.group(1).strip()
            labels.setdefault(lbl, []).append(rel)
        for m in re.finditer(r"\\(?:eq)?ref\{([^}]+)\}", clean):
            for r in m.group(1).split(","):
                refs.append((rel, r.strip()))
        for m in re.finditer(r"\\cite(?:\[[^\]]*\])?\{([^}]+)\}", clean):
            for c in m.group(1).split(","):
                cites.append((rel, c.strip()))
        if rel == "paper/main.tex":
            for name in re.findall(r"\\(?:input|include)\{([^}]+)\}", clean):
                included = PAPER_DIR / name
                input_targets.append((included if included.suffix else included.with_suffix(".tex")).resolve())
            for m in re.finditer(r"\\bibitem(?:\[[^\]]*\])?\{([^}]+)\}", clean):
                bibkeys.add(m.group(1).strip())

    dup_labels = {k: v for k, v in labels.items() if len(v) > 1}
    missing_refs = [{"file": f, "label": r} for f, r in refs if r not in labels]
    missing_cites = [{"file": f, "cite_key": c} for f, c in cites if c not in bibkeys]
    unused_bibkeys = sorted(bibkeys - {c for _, c in cites})

    # Non-destructive 2-pass pdflatex compile test into /tmp
    pdflatex_bin = shutil.which("pdflatex")
    compile_check: Dict[str, Any] = {"pdflatex_available": pdflatex_bin is not None, "status": "not_run", "passed": False}
    compile_ok = False
    if pdflatex_bin:
        with tempfile.TemporaryDirectory(prefix="hp_audit_tex_") as tmpdir:
            cmd = [
                pdflatex_bin,
                "-interaction=nonstopmode",
                "-halt-on-error",
                "-no-shell-escape",
                f"-output-directory={tmpdir}",
                "main.tex",
            ]
            p1 = subprocess.run(cmd, cwd=str(PAPER_DIR), capture_output=True, encoding="latin-1", errors="replace")
            p2 = subprocess.run(cmd, cwd=str(PAPER_DIR), capture_output=True, encoding="latin-1", errors="replace")
            log2 = p2.stdout + "\n" + p2.stderr
            undef_lines = [ln for ln in log2.splitlines() if "undefined" in ln.lower() or "multiply defined" in ln.lower() or ln.startswith("!")]
            out_pdf = Path(tmpdir) / "main.pdf"
            compile_ok = (p1.returncode == 0 and p2.returncode == 0 and out_pdf.exists() and len(undef_lines) == 0)
            compile_check.update({
                "status": "passed" if compile_ok else "failed",
                "pass1_exit_code": p1.returncode,
                "pass2_exit_code": p2.returncode,
                "compiled_pdf_bytes": out_pdf.stat().st_size if out_pdf.exists() else 0,
                "undefined_or_error_lines": undef_lines,
                "passed": compile_ok,
            })

    included_paths = {(PAPER_DIR / path).resolve() for _, path in includegraphics_hits}
    missing_figure_inclusions = sorted(stem for stem in expected_stems
                                      if (fig_dir / f"{stem}.pdf").resolve() not in included_paths)
    chapter_inclusion_ok = (len(chapters) == len(module_ids) and chapter_ids == module_ids
                            and len(input_targets) == len(expected_sections)
                            and set(input_targets) == set(expected_sections))
    latex_ok = (
        chapter_inclusion_ok and
        len(dup_labels) == 0
        and len(missing_refs) == 0
        and len(missing_cites) == 0
        and len(macro_hygiene_violations) == 0
        and not missing_figure_inclusions
    )

    return {
        "passed": bool(figs_ok and latex_ok and compile_ok),
        "status": ("failed" if not (figs_ok and latex_ok)
                   else "incomplete" if not pdflatex_bin else "passed" if compile_ok else "failed"),
        "figures_ok": figs_ok,
        "figure_provenance": provenance,
        "figures": fig_status,
        "latex_integrity": {
            "passed": latex_ok and compile_ok,
            "total_tex_files": len(tex_files),
            "module_chapters_included": len(set(chapters) & set(input_targets)),
            "expected_module_chapters": len(module_ids),
            "all_expected_inputs_included_once": chapter_inclusion_ok,
            "total_labels": len(labels),
            "total_refs": len(refs),
            "total_cites": len(cites),
            "total_bibkeys": len(bibkeys),
            "duplicate_labels": dup_labels,
            "missing_refs": missing_refs,
            "missing_cites": missing_cites,
            "unused_bibkeys": unused_bibkeys,
            "section_macro_hygiene_violations": macro_hygiene_violations,
            "pdflatex_2pass_check": compile_check,
        },
        "pending_manuscript_integration_notes": {
            "includegraphics_count_in_tex": len(includegraphics_hits),
            "missing_expected_figure_inclusions": missing_figure_inclusions,
            "figures_not_yet_embedded_in_tex": (len(includegraphics_hits) == 0),
            "hardcoded_section_number_count": len(hardcoded_section_refs),
            "hardcoded_section_number_samples": hardcoded_section_refs[:20],
        },
    }


# =============================================================================
# PILLAR 5: CROSS-MODULE SIGN CONVENTIONS & MANUSCRIPT RECONCILIATION
# =============================================================================

def run_pillar_5_conventions_and_reconciliation() -> Dict[str, Any]:
    """
    Check two literal sign spellings, numerical branch signs and selected
    scalar values in module outputs and the historical certificate summary.
    """
    # 1. Check generator sign in all prime-only solver code (must NOT replace +i d/dx with -i d/dx)
    sign_audit: Dict[str, Any] = {}
    sign_ok = True
    for rel in (
        "00_shared_spec/conventions.py",
        "03_weil_gns_dilation_operator/weil_gns_operator.py",
        "04_multiplicity_obstruction_and_fock_lift/fejer_weil_multiplicity.py",
        "07_suzuki_compressions_simplicity/suzuki_simplicity_test.py",
        "09_prime_only_spectral_numerics/prime_only_hp_solver.py",
        "15_explanatory_krein_ghost_operator/krein_ghost_hp_operator.py",
    ):
        txt = (RESEARCH_DIR / rel).read_text(encoding="utf-8")
        has_minus_idx = ("-i d/dx" in txt or "-i * d/dx" in txt)
        if has_minus_idx:
            sign_ok = False
        sign_audit[rel] = {"contains_flipped_minus_i_ddx": has_minus_idx}

    # Check asymmetry sign in 03 and 09 (complex chi_5_1 must put lowest positive near +6.1836, negative near -4.1329)
    d03 = json.loads((RESEARCH_DIR / "03_weil_gns_dilation_operator/weil_matrix_results.json").read_text())
    d09 = json.loads((RESEARCH_DIR / "09_prime_only_spectral_numerics/prime_eigenvalues.json").read_text())
    d05 = json.loads((RESEARCH_DIR / "05_hermite_biehler_de_branges/hb_phase_results.json").read_text())
    d07 = json.loads((RESEARCH_DIR / "07_suzuki_compressions_simplicity/suzuki_simplicity.json").read_text())
    d08 = json.loads((RESEARCH_DIR / "08_connes_adelic_spectral_triple/adelic_dedekind_results.json").read_text())
    d10 = json.loads((RESEARCH_DIR / "10_berry_keating_semiclassical_gue/weyl_det_results.json").read_text())
    d16 = json.loads((RESEARCH_DIR / "16_concrete_l2_dirac_schrodinger/concrete_l2_results.json").read_text())
    cs = json.loads((RESEARCH_DIR / "12_computer_certificates/historical/certificates_summary.json").read_text())["certificates"]
    ref = json.loads((RESEARCH_DIR / "00_shared_spec/reference_zeros_for_validation_only.json").read_text())["characters"]

    pos_03 = d03["results"]["chi_5_1"]["T5.5_N16"]["lowest_positive_eigenvalues"][0]
    neg_03 = d03["results"]["chi_5_1"]["T5.5_N16"]["lowest_negative_eigenvalues"][0]
    trajectory = d09["characters"]["chi_5_1"]["trajectories"]["8.5"]
    pos_branch = trajectory["certified_positive"]
    neg_branch = trajectory["certified_negative_desc"]
    pos_09 = pos_branch[0]["eigenvalue"] if pos_branch else None
    neg_09 = neg_branch[0]["eigenvalue"] if neg_branch else None
    ref_pos = float(ref["chi_5_1"]["first_5_pos_zeros"][0])
    ref_neg = float(ref["chi_5_1"]["first_5_neg_zeros_desc"][0])

    sign_match_03 = abs(pos_03 - ref_pos) < 1e-4 and abs(neg_03 - ref_neg) < 1e-4
    sign_match_09 = pos_09 is not None and neg_09 is not None and abs(pos_09 - ref_pos) < 1e-7 and abs(neg_09 - ref_neg) < 1e-8

    # 2. Cross-module consistency checks
    # 2a: B_chi between Module 05 and Module 10 for chi_5_1
    b_05 = float(d05["characters"]["chi_5_1"]["B_chi"])
    b_10 = float(d10["spectral_determinant"]["chi_5_1"]["B_chi_real"])
    b_match = abs(b_05 - b_10) < 1e-15

    # 2b: S_3(zeta; 0) between Module 07 and Cert C3
    s3_07 = d07["characters"]["zeta"]["runs_z0_0"]["tau_2.5"]["S_k_arithmetic_moments"]["3"]
    s3_c3_lo = float(cs["C3"]["trace_power_simplicity"]["zeta"]["by_k"]["3"]["S_k_lo"])
    s3_c3_hi = float(cs["C3"]["trace_power_simplicity"]["zeta"]["by_k"]["3"]["S_k_hi"])
    s3_match = (s3_c3_lo - 1e-18) <= s3_07 <= (s3_c3_hi + 1e-18)

    # 2c: C1 zeta T=4.0 min pivot matches section_certificates.tex Table value 2.7479e-12
    c1_piv_zeta_T4 = cs["C1"]["results"]["zeta"]["T4.0_N8"]["min_pivot"]["mid"]
    c1_match = abs(c1_piv_zeta_T4 - 2.7478895097876215e-12) < 1e-18

    # 2d: Module 08 closest Q(zeta_5) inter-character pair gap matches sec13_conclusion.tex (~1.87e-4)
    q5_gap = d08["qzeta5_spectral_splitting"]["closest_inter_character_pairs_in_0_100"][0]["gap"]
    q5_match = abs(q5_gap - 1.867e-4) < 1e-6

    # 2e: Module 16 chi_5_1 p=2 turn-on s2 = 0.5*(log(2)-0.4)
    s2_16 = d16["part_a_l2_dirac_and_susy"]["chi_5_1"]["s2_p2_horizon"]
    s2_exact = 0.5 * (math.log(2.0) - 0.4)
    s2_match = abs(s2_16 - s2_exact) < 1e-14

    all_reconciled = sign_ok and sign_match_03 and sign_match_09 and b_match and s3_match and c1_match and q5_match and s2_match
    return {
        "passed": all_reconciled,
        "generator_sign_audit": sign_audit,
        "complex_chi5_1_asymmetry_sign_verified": {
            "module_03_pos_neg": [pos_03, neg_03],
            "module_09_pos_neg": [pos_09, neg_09],
            "reference_pos_neg": [ref_pos, ref_neg],
            "module_03_ok": sign_match_03,
            "module_09_ok": sign_match_09,
        },
        "certificate_comparison_source": "12_computer_certificates/historical/certificates_summary.json",
        "cross_module_reconciliation": {
            "B_chi_5_1_mod05_vs_mod10": {"b_05": b_05, "b_10": b_10, "diff": abs(b_05 - b_10), "ok": b_match},
            "S3_zeta_mod07_vs_C3": {"s3_07": s3_07, "s3_c3_interval": [s3_c3_lo, s3_c3_hi], "ok": s3_match},
            "C1_zeta_T4_min_pivot": {"val": c1_piv_zeta_T4, "ok": c1_match},
            "Qzeta5_closest_pair_gap_mod08": {"gap": q5_gap, "ok": q5_match},
            "p2_horizon_mod16": {"s2_16": s2_16, "s2_exact": s2_exact, "ok": s2_match},
        },
    }


# =============================================================================
# PILLAR 6: LEAN 4 KERNEL & ZERO-SORRY AUDIT (17_lean4_formalization/)
# =============================================================================

def _strip_lean_comments_and_strings(text: str) -> str:
    """Strip `--` comments, nested `/- ... -/` block comments, and strings while preserving line numbers."""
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


def _find_lake_for_audit() -> Tuple[Optional[str], Dict[str, str]]:
    """Locate Lean 4 `lake` binary and sandbox-safe environment variables."""
    env = os.environ.copy()
    found = shutil.which("lake", path=env.get("PATH"))
    return found, env


def run_pillar_6_lean4_kernel_audit() -> Dict[str, Any]:
    """
    Independently verify `17_lean4_formalization/`:
    1. Scan every `.lean` file (comment/string-stripped) for zero `sorry`,
       `admit`, `axiom`, `unsafe`, `sorryAx`, `@[extern]`, `@[implemented_by]`.
    2. Check `.olean` presence and mtime freshness across all 11 modules.
    3. Execute a fresh standalone temporary Lean probe importing `HilbertPolyaAlpoge`
       with `lake env lean` and verify `#print axioms` dependencies are strictly
       a subset of `{propext, Classical.choice, Quot.sound}`.
    4. Validate `lean_verification_report.json` under strict RFC 8259.
    """
    lean_dir = RESEARCH_DIR / "17_lean4_formalization"
    if not lean_dir.exists():
        return {"passed": False, "error": "Missing 17_lean4_formalization directory"}

    expected_modules = [
        "HilbertPolyaAlpoge.lean",
        "HilbertPolyaAlpoge/CoreDefs.lean",
        "HilbertPolyaAlpoge/CompletedXiAndMathlibBridge.lean",
        "HilbertPolyaAlpoge/KreinGhostElimination.lean",
        "HilbertPolyaAlpoge/AlpogeThetaPositivity.lean",
        "HilbertPolyaAlpoge/WeilGNSAndMultiplicity.lean",
        "HilbertPolyaAlpoge/HermiteBiehlerAndSuzuki.lean",
        "HilbertPolyaAlpoge/ConcreteL2DiracSchrodinger.lean",
        "HilbertPolyaAlpoge/AdelicGLdAndNumerics.lean",
        "HilbertPolyaAlpoge/MainTheorems.lean",
        "HilbertPolyaAlpoge/AxiomAudit.lean",
    ]
    forbidden_pats = {
        "sorry": re.compile(r"\bsorry\b"),
        "admit": re.compile(r"\badmit\b"),
        "axiom": re.compile(r"\baxiom\b"),
        "unsafe": re.compile(r"\bunsafe\b"),
        "sorryAx": re.compile(r"\bsorryAx\b"),
        "extern_attr": re.compile(r"@\[[^\]]*\bextern\b"),
        "implemented_by_attr": re.compile(r"@\[[^\]]*\bimplemented_by\b"),
    }
    build_lib = lean_dir / ".lake" / "build" / "lib" / "lean"

    discovered = sorted(
        ([lean_dir / "HilbertPolyaAlpoge.lean"] if (lean_dir / "HilbertPolyaAlpoge.lean").exists() else [])
        + sorted((lean_dir / "HilbertPolyaAlpoge").glob("*.lean"))
    )
    discovered_rels = [str(p.relative_to(lean_dir)) for p in discovered]
    all_modules_present = all(m in discovered_rels for m in expected_modules)

    file_checks: Dict[str, Any] = {}
    total_lines = 0
    total_forbidden = 0
    stale_or_missing_oleans: List[str] = []

    for p in discovered:
        rel = str(p.relative_to(lean_dir))
        raw = p.read_text(encoding="utf-8")
        total_lines += len(raw.splitlines())
        stripped = _strip_lean_comments_and_strings(raw)
        hits: Dict[str, int] = {}
        for k, pat in forbidden_pats.items():
            cnt = len(pat.findall(stripped))
            if cnt > 0:
                hits[k] = cnt
                total_forbidden += cnt
        olean_p = build_lib / Path(rel).with_suffix(".olean")
        exists = olean_p.exists()
        fresh = exists and (olean_p.stat().st_mtime + 1e-6 >= p.stat().st_mtime)
        if not fresh:
            stale_or_missing_oleans.append(rel)
        file_checks[rel] = {
            "lines": len(raw.splitlines()),
            "forbidden_hits": hits,
            "olean_exists": exists,
            "olean_fresh": fresh,
            "olean_bytes": olean_p.stat().st_size if exists else 0,
        }

    # Live kernel probe via isolated temporary file importing HilbertPolyaAlpoge
    probe_decls = [
        "HilbertPolyaAlpoge.causal_hilbert_polya_arrow_to_rh_and_dirichlet_grh",
        "HilbertPolyaAlpoge.unconditional_hilbert_polya_structural_bundle",
        "HilbertPolyaAlpoge.alpoge_grh_yields_four_tier_hilbert_polya_realizations",
        "HilbertPolyaAlpoge.riemannHypothesis_iff_riemannZetaZerosOnLine",
        "HilbertPolyaAlpoge.dirichletL_zerosOnLine_of_nonvanishing",
        "HilbertPolyaAlpoge.causal_rallis_theta_ghost_elimination",
        "HilbertPolyaAlpoge.positivityTransfer_weil_strict_pos",
        "HilbertPolyaAlpoge.fejer_weil_multiplicity_limit",
        "HilbertPolyaAlpoge.H_fock_exact_multiplicity",
        "HilbertPolyaAlpoge.strict_hb_of_hadamard_real_zeros",
        "HilbertPolyaAlpoge.suzuki_simplicity_window_certificate_of_defect",
        "HilbertPolyaAlpoge.dirac_ode_iff_canonical_ode",
        "HilbertPolyaAlpoge.witten_susy_square_factorization",
        "HilbertPolyaAlpoge.kgl_causal_lightcone_agreement",
        "HilbertPolyaAlpoge.confining_wkb_exact_action",
        "HilbertPolyaAlpoge.bk_no_point_spectrum",
        "HilbertPolyaAlpoge.artin_dedekind_direct_sum_multiplicity",
        "HilbertPolyaAlpoge.AutomorphicSpectralPackage.gl_d_automorphic_hilbert_polya_tfae",
    ]
    allowed_axioms = {"propext", "Classical.choice", "Quot.sound"}
    lake_bin, lake_env = _find_lake_for_audit()
    probe_result: Dict[str, Any] = {"lake_available": lake_bin is not None, "status": "not_run", "passed": False}
    probe_ok = False
    if lake_bin:
        with tempfile.TemporaryDirectory(prefix="hp_audit_lean_") as tmpdir:
            probe_path = Path(tmpdir) / "ProbeAudit.lean"
            probe_lines = ["module", "", "public import HilbertPolyaAlpoge", ""]
            probe_lines.extend(f"#print axioms {d}" for d in probe_decls)
            probe_lines.append("")
            probe_path.write_text("\n".join(probe_lines), encoding="utf-8")

            proc = subprocess.run(
                [lake_bin, "env", "lean", str(probe_path)],
                cwd=str(lean_dir),
                env=lake_env,
                capture_output=True,
                text=True,
                timeout=180,
            )
            combined = proc.stdout + ("\n" + proc.stderr if proc.stderr else "")
            ax_re = re.compile(
                r"(?:info:[^\n]*:\s*)?'([^']+)'\s+(?:depends on axioms:\s*\[([^\]]+)\]|does not depend on any axioms)",
                re.DOTALL,
            )
            parsed: List[Dict[str, Any]] = []
            disallowed: List[Dict[str, Any]] = []
            for m in ax_re.finditer(combined):
                decl = m.group(1).strip()
                raw_ax = m.group(2)
                axs = [] if raw_ax is None else [a.strip() for a in raw_ax.split(",") if a.strip()]
                bad = [a for a in axs if a not in allowed_axioms]
                rec = {"declaration": decl, "axioms": axs, "disallowed": bad}
                parsed.append(rec)
                if bad:
                    disallowed.append(rec)

            err_lines = [ln for ln in combined.splitlines() if ": error:" in ln or ln.startswith("error:")]
            warn_lines = [ln for ln in combined.splitlines() if ": warning:" in ln or ln.startswith("warning:")]
            parsed_names = {r["declaration"] for r in parsed}
            missing = [d for d in probe_decls if d not in parsed_names]
            has_sorry_ax = ("sorryAx" in combined)
            probe_ok = (
                proc.returncode == 0
                and len(err_lines) == 0
                and len(warn_lines) == 0
                and not has_sorry_ax
                and len(disallowed) == 0
                and len(missing) == 0
                and len(parsed) == len(probe_decls)
            )
            probe_result.update({
                "status": "passed" if probe_ok else "failed",
                "passed": probe_ok,
                "exit_code": proc.returncode,
                "probed_count": len(parsed),
                "expected_count": len(probe_decls),
                "missing_declarations": missing,
                "disallowed_axioms": disallowed,
                "contains_sorryAx": has_sorry_ax,
                "error_lines": err_lines,
                "warning_lines": warn_lines,
                "probed_declarations": parsed,
            })

    # Verify lean_verification_report.json strict RFC-8259 & pass flag
    rep_path = lean_dir / "lean_verification_report.json"
    rep_ok = False
    rep_info: Dict[str, Any] = {"exists": rep_path.exists()}
    if rep_path.exists():
        rep_data, strict_ok, bad_vals = _load_json_strict_info(rep_path)
        rep_ok = bool(strict_ok and len(bad_vals) == 0 and rep_data.get("all_passed") is True)
        rep_info.update({
            "strict_rfc8259_json": strict_ok,
            "nan_inf_count": len(bad_vals),
            "report_all_passed": rep_data.get("all_passed"),
            "reported_totals": rep_data.get("source_and_build_audit", {}).get("totals"),
            "reported_axiom_count": rep_data.get("kernel_axiom_audit", {}).get("audited_count"),
            "passed": rep_ok,
        })

    passed = bool(
        all_modules_present
        and total_forbidden == 0
        and len(stale_or_missing_oleans) == 0
        and probe_ok
        and rep_ok
    )
    return {
        "passed": passed,
        "status": ("passed" if passed else "incomplete" if not lake_bin and all_modules_present
                   and total_forbidden == 0 and rep_ok else "failed"),
        "all_expected_modules_present": all_modules_present,
        "total_lean_files": len(discovered),
        "total_lean_lines": total_lines,
        "forbidden_hits_total": total_forbidden,
        "stale_or_missing_oleans": stale_or_missing_oleans,
        "file_checks": file_checks,
        "live_kernel_probe": probe_result,
        "verification_report_check": rep_info,
    }


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=AUDIT_DIR / "audit_run.json",
                        help="Path for this run's JSON (default: research/14_referee_audit/audit_run.json)")
    args = parser.parse_args()
    if args.output.resolve() == (AUDIT_DIR / "audit_final.json").resolve():
        parser.error("audit_final.json is the archived release snapshot; use a fresh output path")
    t0 = time.time()
    print("=" * 72)
    print("REPOSITORY EVIDENCE CHECKS (MODULE 14)")
    print("=" * 72)

    checks = (
        ("pillar_1_ast_anti_circularity", run_pillar_1_ast_audit),
        ("pillar_2_independent_50dps_math", run_pillar_2_independent_math),
        ("pillar_3_certificates_and_module_jsons", run_pillar_3_json_audit),
        ("pillar_4_figures_and_latex_integrity", run_pillar_4_figures_and_latex),
        ("pillar_5_conventions_and_reconciliation", run_pillar_5_conventions_and_reconciliation),
        ("pillar_6_lean4_kernel_verification", run_pillar_6_lean4_kernel_audit),
    )
    pillars = {}
    for name, check in checks:
        try:
            result = check()
        except Exception as exc:
            # Keep the completed checks and run the remaining independent checks.
            result = {"passed": False, "status": "error", "error": f"{type(exc).__name__}: {exc}"}
        result.setdefault("status", "passed" if result["passed"] else "failed")
        pillars[name] = result
        print(f"{name}: {result['status']}")

    statuses = {p["status"] for p in pillars.values()}
    status = "failed" if statuses & {"error", "failed"} else "incomplete" if "incomplete" in statuses else "passed"
    elapsed = round(time.time() - t0, 3)
    payload = {
        "audit_suite": "repository_evidence_checks",
        "schema_version": 2,
        "driver_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "timestamp_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        "elapsed_seconds": elapsed,
        "status": status,
        "all_passed": status == "passed",
        "certification_status": "not_established",
        "pillar_summary": {name: result["status"] for name, result in pillars.items()},
        "pillars": pillars,
    }

    out_path = args.output
    out_path.write_text(json.dumps(payload, indent=2, allow_nan=False) + "\n", encoding="utf-8")
    print("=" * 72)
    print(f"Repository check status: {status} in {elapsed}s")
    print(f"Saved: {out_path}")
    return {"passed": 0, "failed": 1, "incomplete": 2}[status]


if __name__ == "__main__":
    raise SystemExit(main())
