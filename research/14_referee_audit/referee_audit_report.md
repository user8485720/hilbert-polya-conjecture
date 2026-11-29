# Referee audit of the released evidence

The [archived audit](audit_final.json) records six passing groups of repository checks on 29 November 2026 at 01:39:33 UTC, with an elapsed time of 15.559 seconds. The archive contains no source commit identifier, environment lock, or per-input hashes. Its SHA-256 is `896df875dcb1b0a76b5eb75874b13864ce098b496314f614efa60c6fb92d87bb`. The procedure below produces a separate report for the working copy.

The mathematical question is whether a specified arithmetic construction yields a self-adjoint operator with the claimed spectrum, domain, and multiplicities. Finite Gram matrices, residuals at selected points, and axiom lists for conditional theorems each address a different part of that question. The six checks leave the general identification open.

## What the archive records

| Group | Recorded observation | Scope |
| --- | --- | --- |
| 1. Source dependencies | A scan of selected constructors in modules 03, 04, 06, 07, 09, 15 and 16 and selected helpers found no flagged use in those constructors. | The scan follows named calls within each file and looks for listed symbols and reference paths. Aliases, cross-module data flow, hardcoded ordinates, cached inputs, and dynamic dispatch require separate inspection. The module 07 restriction checks selected assignments and indexing patterns. For example, module 16 uses four rounded zero-like ordinates for an Abel quadrature comparison before its named post-hoc routine. These samples are separate from its eight-level potential fit. |
| 2. Numerical examples | With 55 decimal working digits the driver obtained first positive Ritz values 14.13472540936 for zeta and 6.18359030 for the complex character modulo 5. Both six-dimensional Gram matrices had positive minimum eigenvalues. Other examples sampled completed functions, an injected off-line pair, a gauge identity, and a Dedekind Euler product. | Working precision describes the evaluation. The self-adjoint realization, positivity on the full test space, and control of all zeros require analytic arguments. The sign of the injected pair records a property of the perturbation. |
| 3. JSON reports | The driver read the reported C1–C7 flags and selected numerical fields. The archived JSON reports zero nonfinite values in the figure cache and module 16 output. | This group consumed saved certificate and module outputs. Current diagnostic status and the limitations of interval enclosures are recorded separately in [module 12](../12_computer_certificates/). |
| 4. Figures and manuscript | Eight PDF/PNG pairs passed size and header checks. The record lists 18 TeX files, 393 labels, 593 references and a two-pass TeX build producing 2,161,092 bytes. | Header checks establish file presence and type. The historical driver also allowed a pass when TeX was unavailable. Each figure's numerical and analytic inputs are identified in the [figure guide](../13_figures/README.md). |
| 5. Sign and numerical agreement | For the complex character modulo 5, modules 03 and 09 agree on the signs of the first two branches, near +6.18358 and −4.13290. Selected scalar values matched other summaries or hardcoded tolerances. | This checks the chosen examples and two literal spellings of a generator sign. The comparisons to table values in the old driver used embedded numbers. |
| 6. Lean declarations | The record lists 18 axiom probes in module 17 and cites its saved 64-declaration verification report. | The theorem `causal_hilbert_polya_arrow_to_rh_and_dirichlet_grh` takes witnesses `h_zeta_cap` and `h_dir_cap` as hypotheses. Kernel axiom reports do not discharge theorem arguments. The standalone Lean project is a separate package with a separate verifier. See [the theorem statement](../17_lean4_formalization/HilbertPolyaAlpoge/MainTheorems.lean) and the [standalone package](../../lean/). |

## Reproducing a working-copy check

In an isolated environment with Python, mpmath, pdflatex, and the Lean toolchain and Mathlib revision pinned by module 17, build module 17 and run its verifier. Building from a fresh checkout matters because Lake artifacts are excluded from the release. Run the current module 12 diagnostics first if the report should include fresh numerical results. For a full set of finite diagnostics, use `python3 research/12_computer_certificates/run_all_certificates.py --diagnostics-only`.

```sh
(cd research/17_lean4_formalization && python3 verify_lean_proofs.py)
python3 research/14_referee_audit/independent_hp_audit.py --output /tmp/hp-audit.json
```

The [driver](independent_hp_audit.py) reports the outcome of each group and its own SHA-256. A current run checks all 15 module chapters and both framing sections against the master manuscript, the eight figure inclusions, the rendering inputs and output hashes, and a successful TeX compilation for group 4 to pass. Group 3 checks the current full and part manifest states, record flags, and source hashes. It compares overlapping records for manifests sharing a run ID. Historical numerical comparisons are labeled separately. Group 6 uses the caller's Lake installation and checks the module 17 build products. Exit code 0 means the configured repository checks passed, 1 indicates a failure or error, and 2 indicates an incomplete check when there were no failures. Mathematical certification has its own status field.
