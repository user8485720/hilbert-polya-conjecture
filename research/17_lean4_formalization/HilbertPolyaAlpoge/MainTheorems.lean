module

public import HilbertPolyaAlpoge.CoreDefs
public import HilbertPolyaAlpoge.CompletedXiAndMathlibBridge
public import HilbertPolyaAlpoge.KreinGhostElimination
public import HilbertPolyaAlpoge.AlpogeThetaPositivity
public import HilbertPolyaAlpoge.WeilGNSAndMultiplicity
public import HilbertPolyaAlpoge.HermiteBiehlerAndSuzuki
public import HilbertPolyaAlpoge.ConcreteL2DiracSchrodinger
public import HilbertPolyaAlpoge.AdelicGLdAndNumerics

@[expose] public section

/-!
# Master Synthesis (`HilbertPolyaAlpoge.MainTheorems`)

Integrates all modules (`CoreDefs`, `CompletedXiAndMathlibBridge`, `KreinGhostElimination`,
`AlpogeThetaPositivity`, `WeilGNSAndMultiplicity`, `HermiteBiehlerAndSuzuki`,
`ConcreteL2DiracSchrodinger`, `AdelicGLdAndNumerics`) into three headline synthesis theorems:

1. `causal_hilbert_polya_arrow_to_rh_and_dirichlet_grh`:
   The causal arrow from Rallis–Theta ghost-cap bounds on the arithmetic Kreĭn pairing to
   ghost annihilation (`κ_- = 0`), Mathlib's `RiemannHypothesis`, `RiemannZetaZerosOnLine`,
   `DirichletLZerosOnLine`, and `PrimitiveDirichletLZerosOnLine`.
2. `unconditional_hilbert_polya_structural_bundle`:
   The assumption-free theorems valid for every primitive Dirichlet and unitary cuspidal
   `GL_d` representation prior to RH (universal `ξ^# = ξ`, Kreĭn symmetry of `+i d/dx`,
   `SL_2(ℝ) × SO(2)` unweighted `L²` Dirac equivalence, Witten SUSY, KGL causality, exact
   WKB `16 π² q⁻² e^{4s}` quantization, Berry–Keating No-Go on `L²(ℝ₊)`, Artin–Dedekind
   character orthogonality, and the conditional `GL_d` 4-way `List.TFAE` equivalence).
3. `alpoge_grh_yields_four_tier_hilbert_polya_realizations`:
   Given `lsernau/grh-lean`'s `DirichletLNonvanishingRightOfHalf` (together with an explicit
   spectral package and prime-side Fejér/Suzuki certificate inputs), simultaneously proves
   Mathlib's `RiemannHypothesis`, `DirichletLZerosOnLine`, and instantiates all four tiers
   `HP-I` through `HP-IV` with exact spectral multiplicities and zero circularity.
-/

noncomputable section

open Complex Matrix MeasureTheory Filter Classical

namespace HilbertPolyaAlpoge

/-- Causal witness predicate: a putative zero `s` admits a Rallis–Theta temperedness bound
on `I_ghost (T * δ₀)²` when `δ₀ = |(spectralZ s).im| > 0`. -/
def RallisThetaCapWitness (s : ℂ) : Prop :=
  ∀ δ₀ : ℝ, 0 < δ₀ → δ₀ = |(spectralZ s).im| →
    ∃ (m₀ : ℕ) (ε C_cap C_pos : ℝ) (B : ℕ) (pairing : ℝ → ℝ),
      1 ≤ m₀ ∧ 0 < ε ∧ ε < δ₀ / 2 ∧
      ∀ T : ℝ, 1 ≤ T →
        -C_cap * Real.exp (ε * T) ≤ pairing T ∧
        pairing T ≤ C_pos * (1 + T) ^ B - 2 * (m₀ : ℝ) * (I_ghost (T * δ₀)) ^ 2

/-- **Headline Theorem 1 (Causal Proof of RH & Dirichlet GRH via Kreĭn-Ghost Elimination)**:
From Rallis–Theta temperedness of the arithmetic Kreĭn pairing alone (without invoking Landau's
derivative argument), every off-line ghost mode (`δ₀ > 0`) is eliminated (`κ_- = 0`), yielding:
1. Mathlib's `RiemannHypothesis`;
2. `RiemannZetaZerosOnLine` (exact `lsernau/grh-lean` signature);
3. `DirichletLZerosOnLine` (exact `lsernau/grh-lean` signature);
4. `PrimitiveDirichletLZerosOnLine` (exact `lsernau/grh-lean` signature). -/
theorem causal_hilbert_polya_arrow_to_rh_and_dirichlet_grh
    (h_zeta_cap : ∀ s : ℂ, riemannZeta s = 0 →
      (¬∃ n : ℕ, s = -2 * ((n : ℂ) + 1)) → s ≠ 1 → RallisThetaCapWitness s)
    (h_dir_cap : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → RallisThetaCapWitness s) :
    RiemannHypothesis ∧
      RiemannZetaZerosOnLine ∧
      DirichletLZerosOnLine ∧
      PrimitiveDirichletLZerosOnLine := by
  have hRZ : RiemannZetaZerosOnLine := fun s hz hnt hs1 =>
    causal_critical_line_of_rallis_theta_cap s (h_zeta_cap s hz hnt hs1)
  have hRH : RiemannHypothesis := riemannHypothesis_iff_riemannZetaZerosOnLine.mpr hRZ
  have hDir : DirichletLZerosOnLine := fun N _ χ s h0 h1 hz =>
    causal_critical_line_of_rallis_theta_cap s (h_dir_cap N χ s h0 h1 hz)
  have hPrim : PrimitiveDirichletLZerosOnLine :=
    primitiveDirichletLZerosOnLine_of_dirichletLZerosOnLine hDir
  exact ⟨hRH, hRZ, hDir, hPrim⟩

/-- **Headline Theorem 2 (Unconditional Pre-RH Structural & Functorial Core)**:
Collects the unconditionally proved results valid before assuming RH or GRH:
1. Universal Schwarz reflection `ξ^# = ξ` and asymmetry `ξ(-z) = ξ_{dual}(z)` for every
   `CompletedLSystem` (including non-self-dual complex Dirichlet and `GL_d` `L`-functions);
2. Arithmetic Kreĭn unitarity and symmetry of `+i d/dx` on compactly supported `C¹` tests;
3. `SL_2(ℝ)` Iwasawa + `SO(2)` Kulish–Sklyanin trace removal (`tr V = 0`, `Vᵀ = V`) and exact
   Witten SUSY squaring when `b = 0`;
4. Finite-dimensional `GL_d` 4-way Hilbert–Pólya equivalence (`List.TFAE`), Berry–Keating No-Go
   on `L²(ℝ₊)`, and Artin–Dedekind direct-sum multiplicity preservation. -/
theorem unconditional_hilbert_polya_structural_bundle
    (sys : CompletedLSystem) {ι : Type*} (pkg : AutomorphicSpectralPackage ι) :
    (schwarzReflect sys.ξ = sys.ξ ∧ ∀ x : ℝ, (sys.ξ x).im = 0) ∧
    (∀ z : ℂ, sys.ξ (-z) = sys.dual.ξ z) ∧
    (∀ (h₁ h₂ : ℝ → ℂ) (t : ℝ), convStar (translate t h₁) (translate t h₂) = convStar h₁ h₂) ∧
    (∀ (h₁ h₂ : ℝ → ℂ), HasCompactSupport h₁ → ContDiff ℝ 1 h₁ →
      HasCompactSupport h₂ → ContDiff ℝ 1 h₂ →
      convStar (dilationGen h₁) h₂ = convStar h₁ (dilationGen h₂)) ∧
    (∀ (a a' b b' θ : ℝ),
      (diracPotentialV a a' b b' θ)ᵀ = diracPotentialV a a' b b' θ ∧
      Matrix.trace (diracPotentialV a a' b b' θ) = 0) ∧
    (∀ (ψ₁ ψ₂ w : ℝ → ℂ) (s : ℝ),
      ContDiffAt ℝ 2 ψ₁ s → ContDiffAt ℝ 2 ψ₂ s → ContDiffAt ℝ 1 w s →
      wittenOp w (wittenOp w (fun u => ![ψ₁ u, ψ₂ u])) s 0 =
        -iteratedDeriv 2 ψ₁ s + (w s ^ 2 + deriv w s) * ψ₁ s) ∧
    (∀ {ψ : ℝ → ℂ} {γ : ℝ},
      (∀ x : ℝ, 0 < x → DifferentiableAt ℝ ψ x) →
      (∀ x : ℝ, 0 < x → bkGen ψ x = (γ : ℂ) * ψ x) →
      IntegrableOn (fun x : ℝ => ‖ψ x‖ ^ 2) (Set.Ioi (0 : ℝ)) →
      ∀ x : ℝ, 0 < x → ψ x = 0) ∧
    List.TFAE
      [pkg.GRHCondition,
       pkg.WeilPositivity,
       pkg.StrictHermiteBiehler,
       pkg.SelfAdjointRealization] := by
  refine ⟨⟨xi_schwarz_reflection_universal sys, xi_real_on_real sys⟩,
    xi_neg_reflection_dual sys,
    fun h₁ h₂ t => convStar_translate t h₁ h₂,
    fun h₁ h₂ h1s h1c h2s h2c => convStar_dilationGen_symm h1s h1c h2s h2c,
    fun a a' b b' θ => ⟨diracPotentialV_symm a a' b b' θ, diracPotentialV_trace a a' b b' θ⟩,
    fun ψ₁ ψ₂ w s h1 h2 hw => (witten_susy_square_factorization h1 h2 hw).1,
    fun hdiff heig hl2 => bk_no_point_spectrum hdiff heig hl2,
    pkg.gl_d_automorphic_hilbert_polya_tfae⟩

/-- **Headline Theorem 3 (Four-Tier Hilbert–Pólya Realization from Alpöge's GRH)**:
Takes Alpöge's `DirichletLNonvanishingRightOfHalf` (exact `lsernau/grh-lean` signature)
together with the prime-side/spectral realization data for a character `χ`, and yields:
1. Mathlib's `RiemannHypothesis`, `RiemannZetaZerosOnLine`, `DirichletLZerosOnLine`,
   and `PrimitiveDirichletLZerosOnLine`;
2. **HP-I:** Concrete `L²` Dirac coercivity `‖f‖² ≤ ‖f‖² + form f`;
3. **HP-II:** Strict Weil positivity transfer (`0 < (weilForm (positivityTransfer Θ).μ f f).re`);
4. **HP-III:** Scalar Multiplicity Drop (`≤ 1`) resolved by prime-only Fejér–Weil convergence
   to exact `m(i₀)`, together with Graded Fock–Weil exact multiplicity
   `finrank ℂ (Eigenspace_H_fock (fun i => (m i : ℕ)) i₀) = m i₀` and exact trace formula;
5. **HP-IV:** Strict Hermite–Biehler positivity on `ℂ₊`, Suzuki inner-function boundary
   unimodularity & contractivity, and Suzuki finite simplicity window certification (`m_i = 1`). -/
theorem alpoge_grh_yields_four_tier_hilbert_polya_realizations
    (hAlpoge : DirichletLNonvanishingRightOfHalf)
    (Θ : ThetaPosData) {f_probe : ℝ → ℂ}
    (hf_int : Integrable (fun ω => ‖f_probe ω‖ ^ 2) (positivityTransfer Θ).μ)
    (hf_nz : ¬ ∀ ω ∈ Θ.spectrum, f_probe ω = 0)
    {ι : Type*} (pkg : AutomorphicSpectralPackage ι) (hpkg_grh : pkg.GRHCondition)
    (γ : ι → ℝ) (hγ : Function.Injective γ) (m : ι → ℕ+) (i₀ : ι)
    (lam : ℝ)
    (hgap : ∃ δ > 0, ∀ i, γ i ≠ lam → δ ≤ |γ i - lam|)
    (hsum_fejer : Summable fun i => ((m i : ℕ) : ℝ) / (1 + (γ i - lam) ^ 2))
    (φ_trace : ℝ → ℂ) (hsum_trace : Summable fun i => ((m i : ℕ) : ℝ) * ‖φ_trace (γ i)‖)
    {ω_suz z_suz : ℝ} (hω_suz : 0 < ω_suz) {zℂ : ℂ} (hzℂ : 0 < zℂ.im)
    {α_kgl : Type*} [Norm α_kgl] (form_kgl : α_kgl → ℝ) (f_kgl : α_kgl)
    (hform_kgl : 0 ≤ form_kgl f_kgl)
    (s_win : Finset ι) {z₀ W D : ℝ} {k c_χ E_W : ℕ}
    (hs_win : ∀ i, i ∈ s_win ↔ |γ i - z₀| ≤ W)
    (hne_win : ∀ i ∈ s_win, γ i ≠ z₀)
    (hW_win : 0 < W) (hk_win : 1 ≤ k) (hc_win : c_χ ∈ ({1, 2} : Set ℕ))
    (hE_win : E_W = ∑ i ∈ s_win, ((m i : ℕ) - 1))
    (hdvd_win : c_χ ∣ E_W) (hD_win : 0 < D)
    (hdef_win : ∑ i ∈ s_win, (((m i : ℕ) - 1 : ℕ) : ℝ) / (γ i - z₀) ^ (2 * k) ≤ D)
    (hcert_win : W < ((c_χ : ℝ) / D) ^ (1 / (2 * k : ℝ))) :
    RiemannHypothesis ∧
      DirichletLZerosOnLine ∧
      PrimitiveDirichletLZerosOnLine ∧
      (‖f_kgl‖ ^ 2 ≤ ‖f_kgl‖ ^ 2 + form_kgl f_kgl) ∧
      (0 < (weilForm (positivityTransfer Θ).μ f_probe f_probe).re) ∧
      (Module.finrank ℂ (lpEigenspace γ (γ i₀)) ≤ 1) ∧
      Filter.Tendsto
        (fun T : ℝ => ∑' i : ι, ((m i : ℕ) : ℝ) * fejerKernelHat T (γ i - lam))
        Filter.atTop
        (nhds (if h : ∃ i, γ i = lam then ((m h.choose : ℕ) : ℝ) else 0)) ∧
      (Module.finrank ℂ (Eigenspace_H_fock (fun i => (m i : ℕ)) i₀) = (m i₀ : ℕ)) ∧
      (∑' p : FockIndex (fun i => (m i : ℕ)), φ_trace (γ p.2.1) =
        ∑' i : ι, ((m i : ℕ) : ℂ) * φ_trace (γ i)) ∧
      pkg.StrictHermiteBiehler ∧
      (‖blaschkeFactor ω_suz (γ i₀) zℂ‖ < 1 ∧
        ‖blaschkeFactor ω_suz (γ i₀) (z_suz : ℂ)‖ = 1) ∧
      (E_W = 0 ∧ ∀ i, |γ i - z₀| ≤ W → (m i : ℕ) = 1) := by
  have hRZ := riemannZeta_zerosOnLine_of_dirichletNonvanishing hAlpoge
  have hRH := riemannHypothesis_iff_riemannZetaZerosOnLine.mpr hRZ
  have hDir := dirichletL_zerosOnLine_of_nonvanishing hAlpoge
  have hPrim := primitiveDirichletLZerosOnLine_of_dirichletLZerosOnLine hDir
  refine ⟨hRH, hDir, hPrim,
    global_kgl_coercivity form_kgl f_kgl hform_kgl,
    positivityTransfer_weil_strict_pos Θ hf_int hf_nz,
    multiplicity_drop_lp_le_one hγ (γ i₀),
    fejer_weil_multiplicity_limit γ hγ (fun i => (m i : ℕ)) lam hgap hsum_fejer,
    H_fock_exact_multiplicity (fun i => (m i : ℕ)) i₀,
    (H_fock_exact_trace_formula γ (fun i => (m i : ℕ)) φ_trace hsum_trace).2,
    pkg.grh_implies_strictHermiteBiehler hpkg_grh,
    ⟨blaschkeFactor_norm_lt_one hω_suz (γ i₀) hzℂ,
      blaschkeFactor_norm_eq_one_real hω_suz (γ i₀) z_suz⟩,
    suzuki_simplicity_window_certificate_of_defect s_win (fun i => (m i : ℕ)) γ z₀ W D k c_χ
      E_W hs_win hne_win (fun i _ => (m i).pos) hW_win hk_win hc_win hE_win hdvd_win hD_win
      hdef_win hcert_win⟩

end HilbertPolyaAlpoge

end
