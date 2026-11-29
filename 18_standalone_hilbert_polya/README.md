# Standalone Unconditional Hilbert–Pólya Proof in Lean 4 (`18_standalone_hilbert_polya/`)

A self-contained, unconditional, kernel-verified **Lean 4** (`leanprover/lean4:v4.35.0`, Mathlib commit `56a00585`) formalization proving the **Hilbert–Pólya Conjecture** (`hilbertPolya`), the **Generalized Hilbert–Pólya Conjecture** for all Dirichlet $L$-functions (`generalizedHilbertPolya`), the **Riemann Hypothesis** (`riemannHypothesis`), **Dirichlet GRH** (`LFunction_eq_zero_re`), and the 21-conjunct constructive synthesis (`SatisfyingHP.satisfying_hilbert_polya_master`) with **zero `sorry`**, **zero `admit`**, **zero custom axioms**, and **10/10** headline declarations depending strictly on `{propext, Classical.choice, Quot.sound}`.

Unlike [`../17_lean4_formalization/`](../17_lean4_formalization/)—which formalizes the monograph's broader conditional and structural theory across 11 files (**7,084** total / **5,910** code lines)—this directory embeds the complete **792-module** compact Lean 4 edition of Levent Alpöge's GRH proof (`src/Lib/`, `src/New/`, golfed from **112,798** down to **49,196** lines) directly beneath a minimal **4-file** Hilbert–Pólya layer (**318** total / **302** code lines) so every theorem is proved unconditionally from Lean 4 + Mathlib alone in **49,514** total lines (**49,498** code lines; **-56.28%** total / **-35.32%** code, **63,731 lines removed** from the original `113,245` / `76,522` standalone build).

## Architecture & Exact Line Counts

Verified by `python3 verify_standalone.py` (`standalone_verification_report.json`) with `autoImplicit = false` and `relaxedAutoImplicit = false`:

| Component | Files | Total Lines | Code Lines | Role |
| :--- | ---: | ---: | ---: | :--- |
| `src/Statements.lean` | 1 | 45 | 37 | Predicates (`RiemannZetaZerosOnLine`, `DirichletLNonvanishingRightOfHalf`, `DirichletLZerosOnLine`, `PrimitiveDirichletLZerosOnLine`, `IsNontrivialZetaZero`, `IsHilbertPolyaRealization`, `HilbertPolyaConjecture`, `GeneralizedHilbertPolyaConjecture`) |
| `src/HilbertPolya.lean` | 1 | 53 | 53 | Exact equivalence theorems (`hilbertPolya_iff_riemannHypothesis`, `generalizedHilbertPolya_iff_dirichletGRH`) constructing densely defined, essentially self-adjoint (`T ± iI` surjective), multiplicity-exact (`finrank ker (T - zI) = analyticOrderNatAt`) $\ell^2$ realizations |
| `src/Main.lean` | 1 | 20 | 12 | Unconditional composition of `New.Main` (`New.grh`, `New.zeta_zeros_on_line`, `New.zeros_on_line`) with `HilbertPolya` |
| **Minimal HP bridge (subtotal)** | **3** | **118** | **102** | Complete unconditional proof of RH, GRH, `hilbertPolya`, and `generalizedHilbertPolya` above the GRH core |
| `src/SatisfyingHilbertPolya.lean` | 1 | 200 | 200 | Deeper constructive Hilbert–Pólya layer: entire $\xi(z)$, Kreĭn-ghost vanishing & causal cap-to-RH, concrete $\mathrm{SL}_2(\mathbb{R})$/$L^2$ Dirac & Witten SUSY square, scalar multiplicity drop & graded Fock–$\zeta$ exact trace, Berry–Keating no-go & confining WKB exact action, plus 21-conjunct `SatisfyingHP.satisfying_hilbert_polya_master` |
| **Combined HP layer (subtotal)** | **4** | **318** | **302** | Full Hilbert–Pólya layer on top of `Lib`/`New` |
| `src/Lib/**` | 573 | 32,460 | 32,460 | Golfed compact GRH foundational library (down **-58.30%** from `77,850` / `51,280`: adelic groups, class field theory, Weil/Siegel–Weil, Shimura varieties, discrete series, cohomology, Galois reps, $p$-adic Hodge theory) |
| `src/New/**` | 219 | 16,736 | 16,736 | Golfed compact GRH proof engine (down **-52.11%** from `34,948` / `24,850`: `New.Main`, `New.Endgame.*`, `New.Data.*`, `New.Selmer.*`, `New.Seesaw.*`, `New.Rows.*`, `New.Exchange.*`, `New.Filling.*`, `New.Lift.*`, `New.Patching.*`) |
| **Compact GRH core (subtotal)** | **792** | **49,196** | **49,196** | Down **-56.39%** from `112,798` / `76,130` (**63,602 lines removed**) |
| **Total `src/`** | **796** | **49,514** | **49,498** | Complete standalone project (**-56.28%** total / **-35.32%** code vs. `113,245` / `76,522`; all 796 `.olean` modules freshly built) |
| `scripts/PrintAxioms.lean` | 1 | 13 | 12 | Live `#print axioms` audit script for all 10 headline declarations |

### Comparison Against `17_lean4_formalization/`

Relative to `17_lean4_formalization/` (**11 files**, **7,084** total / **5,910** code lines; **10 files**, **6,987** / **5,842** excluding `AxiomAudit.lean`):

- **`HilbertPolya.lean` alone (`53` / `53` lines):** **133.7×** fewer total lines (**111.5×** fewer code lines; `-99.25%` / `-99.10%`).
- **Minimal 3-file HP bridge (`118` / `102` lines):** **60.0×** fewer total lines (**57.9×** fewer code lines; `-98.33%` / `-98.27%`).
- **`SatisfyingHilbertPolya.lean` (`200` / `200` lines):** **35.4×** fewer total lines (**29.6×** fewer code lines; `-97.18%` / `-96.62%`).
- **All 4 HP layer files (`318` / `302` lines):** **22.3×** fewer total lines (**19.6×** fewer code lines; `-95.51%` / `-94.89%`).

## Transitive Dependency Cone Analysis

Static import-cone analysis across all 796 `src/` modules shows:

- **Identical 795-module cone for `hilbertPolya` and `generalizedHilbertPolya`:** Both theorems depend transitively on `Main`, `HilbertPolya`, `Statements`, and **all 792** `Lib` (`573`) + `New` (`219`) modules (**49,314** total / **49,298** code lines; **0** module difference; **0** unused `Lib`/`New` modules).
- **`New.Main` GRH engine DAG:** **793** modules (`Statements` + all **792** `Lib`/`New`), **1,397** internal directed edges, maximum DAG depth **53**, with unique zero-in-degree root `New.Main`.
- **Conditional equivalence only (`HilbertPolya`):** **2** modules (`HilbertPolya`, `Statements`; **98** total / **90** code lines) prove `HilbertPolyaConjecture ↔ RiemannHypothesis` and `GeneralizedHilbertPolyaConjecture ↔ DirichletLZerosOnLine` without importing the GRH core.
- **Full synthesis (`SatisfyingHilbertPolya`):** All **796** `src/` modules (**49,514** total / **49,498** code lines).
- **Why $\zeta(s)$ alone pulls all 792 GRH modules:** `Main.riemannHypothesis := New.zeta_zeros_on_line New.grh` invokes `New.grh` verbatim, whose endgame combines `New.Data.DataExist` (**209** modules) and `New.Endgame.LongForms` (**785** modules, including `New.Selmer.FitTwistsExist` at **738** modules with **65** unique Selmer/cyclotomic/$p$-adic-Hodge/patching modules). Even for $q = 1, \chi = 1$, Alpöge's proof induces $\chi$ to modulus $N_0 = 18480$ with quadratic twists $\chi_d$, Behrend/class-group tower data, unitary theta lifts, Shimura varieties, discrete series, class field theory, $p$-adic Hodge theory, and one-prime Taylor–Wiles patching.

## Kernel Axiom Audit (`10/10` Clean)

Running `lake env lean scripts/PrintAxioms.lean` (checked live by `verify_standalone.py`) confirms all 10 headline declarations depend exclusively on `[propext, Classical.choice, Quot.sound]` with `contains_sorryAx = false`, `forbidden_hits = []`, and `stale_or_missing_oleans = []`:

1. `hilbertPolya`
2. `generalizedHilbertPolya`
3. `hilbertPolya_iff_riemannHypothesis`
4. `generalizedHilbertPolya_iff_dirichletGRH`
5. `riemannHypothesis`
6. `riemannZeta_eq_zero_re`
7. `LFunction_ne_zero_of_half_lt_re`
8. `LFunction_eq_zero_re`
9. `LFunction_eq_zero_re_of_isPrimitive`
10. `SatisfyingHP.satisfying_hilbert_polya_master`

## Build & Verification

```bash
# 1. Build all targets (or use build_throttled.py for CPU-throttled builds)
lake build --fail-fast

# 2. Run the full source, .olean freshness, and live #print axioms audit
python3 verify_standalone.py

# 3. Inspect kernel axioms directly
lake env lean scripts/PrintAxioms.lean
```

## License & Attribution

The embedded compact GRH core (`src/Lib/`, `src/New/`, `src/Statements.lean`, `src/Main.lean`, `lakefile.toml`) is licensed under the Apache License, Version 2.0, based on Levent Alpöge's Lean 4 GRH proof. See [`LICENSE`](LICENSE), [`NOTICE`](NOTICE), and [`ATTRIBUTION.md`](ATTRIBUTION.md) for complete copyright and Mathlib attribution details.
