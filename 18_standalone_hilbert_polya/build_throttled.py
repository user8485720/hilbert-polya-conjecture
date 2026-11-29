#!/usr/bin/env python3
"""Throttled topological wave builder and reachability checker for `18_standalone_hilbert_polya/`.

Discovers all `.lean` modules under `src/` (excluding any `Swarm/` directory),
parses internal imports to build the module dependency DAG, checks reachability
from `lakefile.toml` `[lean_lib]` roots (`--check-reachability`), and compiles
stale/missing modules in bounded topological waves (`--batch-size`, default 5)
to keep peak memory well below swap thresholds before running a final `lake build`
verification pass across the package's default targets.
"""

from __future__ import annotations

import argparse
import os
import re
import shutil
import subprocess
import sys
import time
import tomllib
from collections import deque
from pathlib import Path
from typing import Dict, List, Optional, Set, Tuple

HERE = Path(__file__).resolve().parent
LAKEFILE_PATH = HERE / "lakefile.toml"
DEFAULT_LAKE_BIN = Path("/tmp/lean_extract/lean-4.35.0-darwin_aarch64/bin/lake")
DEFAULT_LEAN_BIN_DIR = DEFAULT_LAKE_BIN.parent
DEFAULT_ELAN_HOME = Path("/tmp/elan_hp")

IMPORT_RE = re.compile(r"^\s*(?:public\s+)?import\s+([A-Za-z0-9_.]+)")


def strip_lean_comments_and_strings(text: str) -> str:
    """Strip `--` line comments, nested `/- ... -/` block comments, and strings while preserving newlines."""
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


def load_lake_config(lakefile: Path) -> Dict[str, object]:
    """Load `lakefile.toml` configuration."""
    if not lakefile.exists():
        raise FileNotFoundError(f"Missing lakefile.toml at {lakefile}")
    return tomllib.loads(lakefile.read_text(encoding="utf-8"))


def discover_modules(src_dir: Path) -> Dict[str, Path]:
    """Discover all `.lean` modules under `src_dir`, excluding any directory named `Swarm/`."""
    modules: Dict[str, Path] = {}
    for path in sorted(src_dir.rglob("*.lean")):
        rel = path.relative_to(src_dir)
        if "Swarm" in rel.parts[:-1]:
            continue
        mod_name = ".".join(rel.with_suffix("").parts)
        modules[mod_name] = path
    return modules


def build_dependency_dag(
    modules: Dict[str, Path],
) -> Tuple[Dict[str, List[str]], Dict[str, List[str]], Dict[str, int], Dict[str, Set[str]]]:
    """Parse internal imports and construct DAG edges, critical-path depths, and transitive deps."""
    deps: Dict[str, List[str]] = {}
    dependents: Dict[str, List[str]] = {m: [] for m in modules}

    for mod, path in modules.items():
        stripped = strip_lean_comments_and_strings(path.read_text(encoding="utf-8"))
        seen: Set[str] = set()
        mod_deps: List[str] = []
        for line in stripped.splitlines():
            match = IMPORT_RE.match(line)
            if not match:
                continue
            imp = match.group(1)
            if imp in modules and imp != mod and imp not in seen:
                seen.add(imp)
                mod_deps.append(imp)
                dependents[imp].append(mod)
        deps[mod] = mod_deps

    for mod in dependents:
        dependents[mod].sort()

    # Validate DAG acyclicity and compute longest path upward to a root/sink (`depth_to_root`).
    depth_to_root: Dict[str, int] = {}
    state: Dict[str, int] = {}  # 0/absent=unvisited, 1=visiting, 2=done

    def compute_depth(node: str, stack: List[str]) -> int:
        st = state.get(node, 0)
        if st == 2:
            return depth_to_root[node]
        if st == 1:
            cycle = " -> ".join(stack[stack.index(node) :] + [node])
            raise ValueError(f"Cycle detected in module import graph: {cycle}")
        state[node] = 1
        stack.append(node)
        revs = dependents[node]
        d = 0 if not revs else 1 + max(compute_depth(r, stack) for r in revs)
        stack.pop()
        state[node] = 2
        depth_to_root[node] = d
        return d

    for mod in modules:
        if state.get(mod, 0) == 0:
            compute_depth(mod, [])

    # Compute transitive internal dependencies in topological order (bottom-up).
    topo_order = sorted(modules, key=lambda m: depth_to_root[m], reverse=True)
    transitive_deps: Dict[str, Set[str]] = {}
    for mod in topo_order:
        tset: Set[str] = set()
        for dep in deps[mod]:
            tset.add(dep)
            tset.update(transitive_deps[dep])
        transitive_deps[mod] = tset

    return deps, dependents, depth_to_root, transitive_deps


def get_lean_lib_roots(lake_cfg: Dict[str, object], modules: Dict[str, Path]) -> Tuple[List[str], List[str]]:
    """Extract `[lean_lib]` root module names from `lakefile.toml`."""
    roots: List[str] = []
    missing: List[str] = []
    seen: Set[str] = set()

    lean_libs = lake_cfg.get("lean_lib", [])
    if not isinstance(lean_libs, list):
        return roots, missing

    for lib in lean_libs:
        if not isinstance(lib, dict):
            continue
        lib_roots: List[str] = []
        if "roots" in lib and isinstance(lib["roots"], list):
            lib_roots = [str(r) for r in lib["roots"]]
        else:
            name = str(lib.get("name", ""))
            # In Lake, a lean_lib without explicit `roots` defaults to `[name]` when `<name>.lean` exists
            # (or when no `globs` are configured).
            if name and (name in modules or "globs" not in lib):
                lib_roots = [name]

        for r in lib_roots:
            if r in seen:
                continue
            seen.add(r)
            if r in modules:
                roots.append(r)
            else:
                missing.append(r)

    return roots, missing


def check_reachability(
    lake_cfg: Dict[str, object],
    modules: Dict[str, Path],
    deps: Dict[str, List[str]],
) -> int:
    """Compute and print reachability from `lakefile.toml` `[lean_lib]` roots."""
    roots, missing_roots = get_lean_lib_roots(lake_cfg, modules)
    reachable: Set[str] = set(roots)
    queue: deque[str] = deque(roots)
    while queue:
        cur = queue.popleft()
        for dep in deps[cur]:
            if dep not in reachable:
                reachable.add(dep)
                queue.append(dep)

    unreachable = sorted(set(modules) - reachable)
    print(f"Lake [lean_lib] roots: {', '.join(roots) if roots else '(none)'}", flush=True)
    if missing_roots:
        print(f"Warning: configured roots missing from src/: {', '.join(missing_roots)}", flush=True)
    print(f"Total .lean modules (excluding Swarm/): {len(modules)}", flush=True)
    print(f"Reachable modules:   {len(reachable)}", flush=True)
    print(f"Unreachable modules: {len(unreachable)}", flush=True)
    if unreachable:
        print("Unreachable list:", flush=True)
        for mod in unreachable:
            print(f"  - {mod}", flush=True)
    return 0


def olean_path(mod: str, build_lib: Path) -> Path:
    """Return `.olean` artifact path for module `mod`."""
    return build_lib / Path(*mod.split(".")).with_suffix(".olean")


def find_stale_modules(
    modules: Dict[str, Path],
    deps: Dict[str, List[str]],
    transitive_deps: Dict[str, Set[str]],
    build_lib: Path,
) -> Set[str]:
    """Determine which modules lack an up-to-date `.olean` relative to self & transitive deps."""
    src_mtimes: Dict[str, float] = {m: p.stat().st_mtime for m, p in modules.items()}
    ol_paths: Dict[str, Path] = {m: olean_path(m, build_lib) for m in modules}
    ol_mtimes: Dict[str, Optional[float]] = {
        m: (p.stat().st_mtime if p.exists() else None) for m, p in ol_paths.items()
    }

    # Process in bottom-up topological order (fewest transitive deps first) so staleness propagates.
    order = sorted(modules, key=lambda m: (len(transitive_deps[m]), m))
    stale: Set[str] = set()
    for mod in order:
        ol_mtime = ol_mtimes[mod]
        if ol_mtime is None:
            stale.add(mod)
            continue
        if any(d in stale for d in deps[mod]):
            stale.add(mod)
            continue
        if ol_mtime < src_mtimes[mod]:
            stale.add(mod)
            continue
        for tdep in transitive_deps[mod]:
            dep_ol_mtime = ol_mtimes[tdep]
            if dep_ol_mtime is None or ol_mtime < src_mtimes[tdep] or ol_mtime < dep_ol_mtime:
                stale.add(mod)
                break
    return stale


def build_lake_env(threads: int) -> Tuple[str, Dict[str, str]]:
    """Resolve `lake` executable and construct the throttled build environment."""
    env = os.environ.copy()
    env["ELAN_HOME"] = str(DEFAULT_ELAN_HOME)
    env["LEAN_NUM_THREADS"] = str(threads)

    existing_path = env.get("PATH", "/usr/bin:/bin")
    path_parts = [p for p in existing_path.split(os.pathsep) if p and p != str(DEFAULT_LEAN_BIN_DIR)]
    env["PATH"] = os.pathsep.join([str(DEFAULT_LEAN_BIN_DIR), *path_parts])

    if DEFAULT_LAKE_BIN.exists():
        return str(DEFAULT_LAKE_BIN), env
    fallback = shutil.which("lake", path=env["PATH"])
    if fallback:
        return fallback, env
    raise FileNotFoundError(f"Could not find `lake` at {DEFAULT_LAKE_BIN} or on PATH.")


def run_lake(
    lake_bin: str,
    args: List[str],
    env: Dict[str, str],
    verbose: bool = False,
) -> subprocess.CompletedProcess[str]:
    """Execute `lake` in `HERE`, streaming or capturing output cleanly."""
    cmd = [lake_bin, *args]
    if verbose:
        return subprocess.run(cmd, cwd=str(HERE), env=env, text=True)
    return subprocess.run(cmd, cwd=str(HERE), env=env, capture_output=True, text=True)


def run_wave_build(
    lake_cfg: Dict[str, object],
    modules: Dict[str, Path],
    deps: Dict[str, List[str]],
    dependents: Dict[str, List[str]],
    depth_to_root: Dict[str, int],
    transitive_deps: Dict[str, Set[str]],
    batch_size: int,
    threads: int,
    verbose: bool,
) -> int:
    """Build all stale/missing modules in topological waves, then run final `lake build`."""
    build_lib = HERE / ".lake" / "build" / "lib" / "lean"
    stale = find_stale_modules(modules, deps, transitive_deps, build_lib)
    up_to_date = set(modules) - stale
    total_to_build = len(stale)

    print(
        f"Discovered {len(modules)} modules (excluding Swarm/): "
        f"{len(up_to_date)} up-to-date, {total_to_build} to build "
        f"(batch_size={batch_size}, LEAN_NUM_THREADS={threads}).",
        flush=True,
    )

    lake_bin, env = build_lake_env(threads)
    t_start = time.monotonic()

    if total_to_build > 0:
        built: Set[str] = set(up_to_date)
        pending: Set[str] = set(stale)
        done = 0
        wave_num = 0

        while pending:
            ready = sorted(
                (m for m in pending if all(d in built for d in deps[m])),
                key=lambda m: (-depth_to_root[m], -len(dependents[m]), -len(transitive_deps[m]), m),
            )
            if not ready:
                raise RuntimeError(
                    f"No ready modules left while {len(pending)} modules remain pending: "
                    f"{sorted(pending)[:10]}"
                )

            batch = ready[:batch_size]
            wave_num += 1
            wave_t0 = time.monotonic()
            targets = [f"+{m}" for m in batch]
            proc = run_lake(lake_bin, ["build", "--fail-fast", *targets], env=env, verbose=verbose)
            wave_dt = time.monotonic() - wave_t0

            if proc.returncode != 0:
                print(
                    f"[{done}/{total_to_build}] wave {wave_num} FAILED after {wave_dt:.1f}s: "
                    + ", ".join(batch),
                    file=sys.stderr,
                    flush=True,
                )
                if not verbose:
                    if proc.stdout:
                        print(proc.stdout, file=sys.stderr, flush=True)
                    if proc.stderr:
                        print(proc.stderr, file=sys.stderr, flush=True)
                return proc.returncode

            missing_after = [m for m in batch if not olean_path(m, build_lib).exists()]
            if missing_after:
                print(
                    f"Error: wave {wave_num} exited 0 but .olean missing for: {', '.join(missing_after)}",
                    file=sys.stderr,
                    flush=True,
                )
                return 1

            built.update(batch)
            pending.difference_update(batch)
            done += len(batch)
            print(
                f"[{done}/{total_to_build}] wave {wave_num} ({len(batch)} modules, "
                f"{wave_dt:.1f}s elapsed): {', '.join(batch)}",
                flush=True,
            )

    default_targets = lake_cfg.get("defaultTargets", [])
    target_desc = ", ".join(str(t) for t in default_targets) if isinstance(default_targets, list) and default_targets else "defaultTargets"
    print(f"Running final verification pass: lake build ({target_desc})...", flush=True)
    verify_t0 = time.monotonic()
    verify_proc = run_lake(lake_bin, ["build"], env=env, verbose=verbose)
    verify_dt = time.monotonic() - verify_t0

    if verify_proc.returncode != 0:
        print(f"Final `lake build` verification FAILED in {verify_dt:.1f}s.", file=sys.stderr, flush=True)
        if not verbose:
            if verify_proc.stdout:
                print(verify_proc.stdout, file=sys.stderr, flush=True)
            if verify_proc.stderr:
                print(verify_proc.stderr, file=sys.stderr, flush=True)
        return verify_proc.returncode

    total_dt = time.monotonic() - t_start
    print(
        f"Build complete: {len(modules)} modules verified via `lake build` in {verify_dt:.1f}s "
        f"(total {total_dt:.1f}s).",
        flush=True,
    )
    return 0


def parse_args(argv: Optional[List[str]] = None) -> argparse.Namespace:
    """Parse CLI arguments."""
    parser = argparse.ArgumentParser(
        description="Throttled topological wave builder for 18_standalone_hilbert_polya."
    )
    parser.add_argument(
        "--check-reachability",
        action="store_true",
        help="Check reachability of src/ modules from lakefile.toml [lean_lib] roots and exit.",
    )
    parser.add_argument(
        "--batch-size",
        type=int,
        default=5,
        help="Maximum number of ready modules to compile per wave (default: 5).",
    )
    parser.add_argument(
        "--threads",
        type=int,
        default=4,
        help="LEAN_NUM_THREADS passed to lake build (default: 4).",
    )
    parser.add_argument(
        "--verbose",
        "-v",
        action="store_true",
        help="Stream lake build stdout/stderr directly during waves.",
    )
    args = parser.parse_args(argv)
    if args.batch_size < 1:
        parser.error("--batch-size must be >= 1")
    if args.threads < 1:
        parser.error("--threads must be >= 1")
    return args


def main(argv: Optional[List[str]] = None) -> int:
    args = parse_args(argv)
    lake_cfg = load_lake_config(LAKEFILE_PATH)
    src_dir_name = str(lake_cfg.get("srcDir", "src"))
    src_dir = HERE / src_dir_name
    if not src_dir.is_dir():
        raise FileNotFoundError(f"Source directory not found: {src_dir}")

    modules = discover_modules(src_dir)
    deps, dependents, depth_to_root, transitive_deps = build_dependency_dag(modules)

    if args.check_reachability:
        return check_reachability(lake_cfg, modules, deps)

    return run_wave_build(
        lake_cfg=lake_cfg,
        modules=modules,
        deps=deps,
        dependents=dependents,
        depth_to_root=depth_to_root,
        transitive_deps=transitive_deps,
        batch_size=args.batch_size,
        threads=args.threads,
        verbose=args.verbose,
    )


if __name__ == "__main__":
    raise SystemExit(main())
