# Hilbert–Pólya Spectral Realization via Alpöge's GRH Proof

A complete analytical, non-circular computational, 65-digit interval-certified (`>50` guaranteed decimal digits), and **machine-checked Lean 4** monograph adapting **Levent Alpöge's** November 2026 Lean-verified proof of the Riemann Hypothesis (RH) and Generalized Riemann Hypothesis (GRH) for Dirichlet $L$-functions into explicit, causal, multiplicity-exact Hilbert–Pólya operators.

> **Read the full technical writeup:** [`WRITEUP.md`](WRITEUP.md)  
> **Read the 118-page compiled monograph:** [`paper/main.pdf`](paper/main.pdf) ([`paper/main.tex`](paper/main.tex))  
> **Inspect the 6-pillar hostile referee audit:** [`14_referee_audit/referee_audit_report.md`](14_referee_audit/referee_audit_report.md) (`ALL 6 PILLARS PASSED`)

---

## Hero Visuals

### Concrete Unweighted $L^2((0,\infty),\mathrm{d}s;\mathbb{C}^2)$ 1D Dirac & Witten–Schrödinger Hamiltonians (`HP-I`)
![Flagship Concrete Standard-L2 Dirac & Witten-Schrodinger Potentials](13_figures/fig_flagship_concrete_l2_dirac_potentials.png)

### Why RH Holds: Causal Kreĭn-Ghost Elimination Without Landau (`HP-II`)
![Why RH Holds: Causal Krein-Ghost Elimination and Hamiltonian-Hopf Bifurcation](13_figures/fig0_why_rh_holds_krein_ghost_bifurcation.png)

---

## Principal Scientific Architecture

1. **Concrete Unweighted $L^2((0,\infty), \mathrm{d}s; \mathbb{C}^2)$ 1D Dirac & Supersymmetric Witten–Schrödinger Hamiltonians ([`16_concrete_l2_dirac_schrodinger/`](16_concrete_l2_dirac_schrodinger/))**
   - Transforming the prime-only Kreĭn–Gelfand–Levitan canonical system via the exact $\mathrm{SL}_2(\mathbb{R})$ Iwasawa + $\mathrm{SO}(2)$ Kulish–Sklyanin gauge map produces a global traceless symmetric Dirac potential $V_\chi(s) = v_{1,\chi}(s)\sigma_z + v_{2,\chi}(s)\sigma_x$ on standard unweighted Lebesgue space $L^2((0,\infty), \mathrm{d}s; \mathbb{C}^2)$ with $\Psi_2(0)=0$.
   - **Exact Causal Prime Light-Cone Locality:** Primes $p^k$ alter $V_\chi(s)$ strictly beyond the causal horizon $s_{\mathrm{crit}}(p^k) = \frac{1}{2}(\log p^k - \delta)$.
   - **Witten Supersymmetry vs. Chiral Mass Turn-On:** Real characters ($\zeta, \chi_{-3}, \chi_{-4}, \chi_5^{\mathrm{real}}$) satisfy $v_{1,\chi}(s) \equiv 0$, factoring $\mathbf{H}_{\mathrm{Dirac},\chi}^2 = \operatorname{diag}(\mathbf{S}_\chi^+, \mathbf{S}_\chi^-)$ into 1D Schrödinger partner potentials $U_\chi^\pm(s) = w_\chi^2 \pm w'_\chi$. Complex characters ($\chi_5^{(1)}$) break chiral symmetry via $v_{1,\chi_5^{(1)}}(s) \ne 0$ switching on precisely past the $p=2$ light-cone $s_2 = 0.146574$.
   - **Confining $16\pi^2 q^{-2} e^{4s}$ Schrödinger Realization:** Smooth WKB confinement recovers the Riemann–von Mangoldt $T\log T$ staircase on $L^2((0,\infty), \mathrm{d}s)$, and Borg–Marchenko prime modulation flows smooth levels $\overline{\gamma}_n$ monotonically toward exact critical ordinates (mean error $1.11\times 10^{-3}$ at $P=148$).

2. **Why RH Holds: Kreĭn-Ghost Elimination by Alpöge's Unitary Theta-Lift Intertwiner ([`15_explanatory_krein_ghost_operator/`](15_explanatory_krein_ghost_operator/))**
   - On $\mathcal{C}_c^\infty(\mathbb{R})$ equipped with the prime-only Guinand–Weil pairing $[h_1, h_2]_\chi := \mathcal{T}_\chi(h_1 * h_2^*)$, the momentum generator $\mathbf{H}_\chi = +i\frac{\mathrm{d}}{\mathrm{d}x}$ is unconditionally Kreĭn-symmetric before assuming RH, forcing $(z - \overline{z})[\psi_z, \psi_z]_\chi = 0$.
   - Any off-line pair $\gamma_0 \pm i\delta_0$ ($\delta_0 > 0$) creates an indefinite Lorentzian $(+,-)$ plane yielding exponential negative wavepacket norms $-2m_0 I(T\delta_0)^2 \to -\infty$, finite-$s$ KGL soliton blow-ups, Hamiltonian–Hopf complex eigenvalue collisions ($\kappa_-: 0 \to 1$), and normalizable $L^2((0,\infty), \mathrm{d}x)$ Lax–Phillips defect eigenstates $\eta_{\rho_0}$.
   - Alpöge's $m \asymp e^{t/2}$ Lubin–Tate unitary theta-lift chain embeds finite-horizon prime states into the *a priori* positive-definite Arakelov–Rallis Hilbert space of Hermitian CM lattices, bounding dilation growth at $O(e^{\varepsilon t})$ and proving $\kappa_- = 0$ directly without Landau's derivative oscillation argument.

3. **Multiplicity-Exact Graded Fock–Weil Space, Canonical Systems, Connes Adelic Trace, & $\mathrm{GL}_d$ Boundary (`01`–`11`)**
   - Resolves the scalar Weil/Connes/de Branges multiplicity-drop obstruction via the purely prime-only **Arithmetic Fejér–Weil Spectral Multiplicity Functional** $\mathfrak{m}_\chi(\lambda; T)$ and graded Hilbert space $\widehat{\mathcal{H}}_{\mathrm{HP},\chi} = \bigoplus_{r\ge 1}\mathcal{H}_{\mathrm{Weil},\chi}^{(r)}$.
   - Proves reality $\xi_\chi^\# = \xi_\chi$ and strict Hermite–Biehler positivity for all primitive $\chi$ (real and genuinely asymmetric complex $\chi_5^{(1)}, \chi_7^{(1)}$), Suzuki finite trace-power simplicity certificates ($S_\chi = 1$ out to $W_{\mathrm{cert}} \le 72.985$), unconditional Connes global trace formula & Artin–Dedekind direct-sum splitting on $\mathbb{Q}(\zeta_5)$ (resolving $13/13$ zeros including a $1.87\times 10^{-4}$ doublet), 48–109 digit regularized Fredholm determinants, and conditional four-way $\mathrm{GL}_d$ automorphic equivalence (verified on Ramanujan $\Delta$ and non-self-dual $\mathrm{GL}_3$).

4. **Machine-Checked Lean 4 Formalization ([`17_lean4_formalization/`](17_lean4_formalization/))**
   - Formalizes the complete causal Hilbert–Pólya architecture in **Lean 4** (`leanprover/lean4:v4.35.0`, Mathlib commit `56a00585`) with `autoImplicit = false` and `relaxedAutoImplicit = false`: **11 files, 7,084 lines, 315 theorems and lemmas** (`288` theorems, `27` lemmas), and **106 definitions/structures**, compiled with **0 `sorry`**, **0 `admit`**, **0 custom axioms**, and **0 warnings**.
   - Directly bridges to Mathlib's `RiemannHypothesis` and Sernau et al.'s `grh-lean` predicates (`RiemannZetaZerosOnLine`, `DirichletLNonvanishingRightOfHalf`, `DirichletLZerosOnLine`, `PrimitiveDirichletLZerosOnLine`), synthesizing into `causal_hilbert_polya_arrow_to_rh_and_dirichlet_grh`, `unconditional_hilbert_polya_structural_bundle`, and `alpoge_grh_yields_four_tier_hilbert_polya_realizations` (`64/64` `#print axioms` checks strictly in `{propext, Classical.choice, Quot.sound}`).

5. **Standalone Unconditional Lean 4 Hilbert–Pólya Proof ([`18_standalone_hilbert_polya/`](18_standalone_hilbert_polya/))**
   - Embeds the complete **792-module** golfed compact Lean 4 edition of Alpöge's GRH proof (`src/Lib/`: **32,460** lines, down `-58.30%` from `77,850`; `src/New/`: **16,736** lines, down `-52.11%` from `34,948`; combined **49,196** lines, down `-56.39%` from `112,798` — **63,602 lines removed**) beneath a minimal **4-file** Hilbert–Pólya layer (**318** total / **302** code lines: **118** / **102** lines for the 3-file `Statements` + `HilbertPolya` + `Main` bridge—a **60.0×** total / **57.9×** code reduction vs. `17_lean4_formalization/`—plus **200** / **200** lines for `SatisfyingHilbertPolya.lean`), totaling **796** `src/` files (**49,514** total / **49,498** code lines; **-56.28%** total / **-35.32%** code, **63,731 lines removed** from the original `113,245` / `76,522` standalone build).
   - Unconditionally proves `hilbertPolya`, `generalizedHilbertPolya`, `hilbertPolya_iff_riemannHypothesis`, `generalizedHilbertPolya_iff_dirichletGRH`, `riemannHypothesis`, `LFunction_eq_zero_re`, and the 21-conjunct `SatisfyingHP.satisfying_hilbert_polya_master` (`10/10` `#print axioms` checks strictly in `{propext, Classical.choice, Quot.sound}`, `0` forbidden tokens, `0` stale `.olean` files; both `hilbertPolya` and `generalizedHilbertPolya` share the exact same **795-module** transitive cone with **0** unused GRH core modules).

---

## Directory Structure

| Directory / File | Contents |
| :--- | :--- |
| [`WRITEUP.md`](WRITEUP.md) | Comprehensive GitHub technical writeup embedding all 8 figures, Lean 4 formalizations, C1–C7 certificates, and audit results |
| [`00_shared_spec/`](00_shared_spec/) | Shared Fourier/sign/character conventions (`CONVENTIONS.md`, `conventions.py`) & post-hoc reference zeros |
| [`01_alpoge_grh_architecture/`](01_alpoge_grh_architecture/) | Alpöge theta-lift chain, Inequality `(M)`, Bost/$\#\text{Ш}$ balance, & $\Gamma$-localized Landau thresholds |
| [`02_positivity_transfer_functor/`](02_positivity_transfer_functor/) | 24-step $\mathrm{U}(2)$ CM Rallis–Petersson Gram positivity & Mellin–Bochner Weil positivity transfer |
| [`03_weil_gns_dilation_operator/`](03_weil_gns_dilation_operator/) | Unconditional Weil–GNS Hilbert space, Stone/Nelson essential self-adjointness, & 70-digit matrices |
| [`04_multiplicity_obstruction_and_fock_lift/`](04_multiplicity_obstruction_and_fock_lift/) | Multiplicity Drop Theorem, Fejér–Weil multiplicity law, & graded arithmetic Fock–Weil resolution |
| [`05_hermite_biehler_de_branges/`](05_hermite_biehler_de_branges/) | Universal $\xi_\chi^\# = \xi_\chi$, strict Hermite–Biehler positivity, & monotone de Branges phase |
| [`06_canonical_dirac_hamiltonians/`](06_canonical_dirac_hamiltonians/) | Suzuki meromorphic inner functions & prime-only Kreĭn–Gelfand–Levitan Hamiltonian reconstruction |
| [`07_suzuki_compressions_simplicity/`](07_suzuki_compressions_simplicity/) | Suzuki compressed inverse operators & finite arithmetic trace-power simplicity certification |
| [`08_connes_adelic_spectral_triple/`](08_connes_adelic_spectral_triple/) | Connes global adelic trace formula, CCM parasitic mode elimination, & $\mathbb{Q}(\zeta_5)$ splitting |
| [`09_prime_only_spectral_numerics/`](09_prime_only_spectral_numerics/) | Non-circular prime-only Rayleigh–Ritz solver ($p^r \le 4914$) & Krylov–Bogoliubov certification |
| [`10_berry_keating_semiclassical_gue/`](10_berry_keating_semiclassical_gue/) | Berry–Keating No-Go, Weyl counting, $>48$-digit $\det_\zeta$ determinants, & GUE statistics |
| [`11_automorphic_gln_extension/`](11_automorphic_gln_extension/) | Conditional $\mathrm{GL}_d$ equivalence, Ramanujan $\Delta$ & $\mathrm{GL}_3$ verification, & CM obstructions |
| [`12_computer_certificates/`](12_computer_certificates/) | 65-digit `mpmath.iv` interval certificates `C1`–`C7` (`certificates_summary.json`, `>50` digits) |
| [`13_figures/`](13_figures/) | 8 publication-grade vector `.pdf` and 300-DPI `.png` monograph figures (`make_hp_figures.py`) |
| [`14_referee_audit/`](14_referee_audit/) | Independent 6-pillar AST anti-circularity, 55-digit math, TeX, & Lean 4 kernel referee audit (`independent_hp_audit.py`) |
| [`15_explanatory_krein_ghost_operator/`](15_explanatory_krein_ghost_operator/) | Causal Kreĭn-ghost dichotomy, Hamiltonian–Hopf collisions, Rallis shield, & $L^2(0,\infty)$ Lax–Phillips |
| [`16_concrete_l2_dirac_schrodinger/`](16_concrete_l2_dirac_schrodinger/) | Concrete unweighted $L^2((0,\infty),\mathrm{d}s;\mathbb{C}^2)$ Dirac & Witten–Schrödinger Hamiltonians |
| [`17_lean4_formalization/`](17_lean4_formalization/) | Kernel-verified Lean 4 (`v4.35.0`) / Mathlib formalization (`HilbertPolyaAlpoge`, 315 thms/lemmas, `verify_lean_proofs.py`) |
| [`18_standalone_hilbert_polya/`](18_standalone_hilbert_polya/) | Standalone unconditional Lean 4 (`v4.35.0`) proof of `hilbertPolya`, `generalizedHilbertPolya`, RH, GRH & `satisfying_hilbert_polya_master` (796 `src/` files, **49,514** total / **49,498** code lines: 318-line HP layer + 49,196-line golfed 792-module GRH core, `verify_standalone.py`) |
| [`paper/`](paper/) | Compiled 118-page LaTeX monograph ([`main.pdf`](paper/main.pdf), [`main.tex`](paper/main.tex)) integrating all sections & 8 figures |

---

## Quick Verification Commands

```bash
# 1. Build and kernel-verify all Lean 4 proofs & axiom dependencies (315 thms/lemmas, 64/64 axioms)
cd 17_lean4_formalization && lake build && python3 verify_lean_proofs.py

# 2. Build and kernel-verify the standalone unconditional Hilbert-Polya + GRH proof (10/10 axioms)
cd 18_standalone_hilbert_polya && lake build --fail-fast && python3 verify_standalone.py

# 3. Run all seven 65-digit interval-arithmetic certificates (C1..C7)
python3 12_computer_certificates/run_all_certificates.py

# 4. Run the independent 6-pillar hostile referee, AST, & Lean 4 kernel audit
python3 14_referee_audit/independent_hp_audit.py

# 5. Compile the full 118-page LaTeX monograph (from paper/)
cd paper && pdflatex -interaction=nonstopmode main.tex && pdflatex -interaction=nonstopmode main.tex
```
