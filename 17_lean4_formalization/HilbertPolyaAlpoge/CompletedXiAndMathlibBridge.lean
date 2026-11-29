module

public import HilbertPolyaAlpoge.CoreDefs
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.NumberTheory.LSeries.Dirichlet
public import Mathlib.NumberTheory.LSeries.DirichletContinuation

@[expose] public section

/-!
# Universal Completed `ξ_χ` Reality, Spectral Asymmetry, and Mathlib/`grh-lean` Bridge

Implements Section 8 / Section 13 universal Schwarz-reflection reality and spectral
asymmetry for completed L-functions, together with the direct bridge to Mathlib's
`RiemannHypothesis` and `lsernau/grh-lean`'s `Statements.lean` predicates:

* `CompletedLSystem`: abstract completed L-function package `(Λ, Λ_dual, ε, u)` with
  functional equation `Λ(s) = ε Λ_dual(1 - s)`, conjugation symmetry
  `conj(Λ(conj s)) = Λ_dual(s)`, `‖ε‖ = 1`, `u ^ 2 = ε⁻¹`, and `‖u‖ = 1`.
* `xi_schwarz_reflection_universal` & `xi_real_on_real`: universal Schwarz reflection
  `ξ^# = ξ` and reality `(ξ x).im = 0` for real `x`, valid even for non-self-dual
  complex Dirichlet characters `χ` and non-self-dual `GL_d` automorphic representations.
* `CompletedLSystem.dual`, `xi_neg_reflection_dual`, `xi_even_of_selfDual`, and
  `even_xi_linear_constant_zero`: duality `ξ(-z) = ξ_dual(z)`, evenness in the
  self-dual case, and vanishing of the Hadamard linear constant `deriv f 0 = 0`.
* Exact `lsernau/grh-lean` (`Statements.lean`) compatibility definitions
  (`RiemannZetaZerosOnLine`, `DirichletLNonvanishingRightOfHalf`, `DirichletLZerosOnLine`,
  `PrimitiveDirichletLZerosOnLine`) and bridges to Mathlib's `RiemannHypothesis` and
  spectral coordinates `s = 1 / 2 + I * z`.
-/

noncomputable section

open Complex DirichletCharacter

namespace HilbertPolyaAlpoge

/-! ## 1. Universal Completed L-System and Schwarz-Reflection Reality -/

/-- Abstract completed L-function system `(Λ, Λ_dual, ε, u)` satisfying the functional
equation `Λ s = ε * Λ_dual (1 - s)`, conjugation symmetry, and unit root-number
normalization `u ^ 2 = ε⁻¹`. -/
structure CompletedLSystem where
  Λ : ℂ → ℂ
  Λ_dual : ℂ → ℂ
  ε : ℂ
  u : ℂ
  funcEq : ∀ s : ℂ, Λ s = ε * Λ_dual (1 - s)
  conjSymm : ∀ s : ℂ, starRingEnd ℂ (Λ (starRingEnd ℂ s)) = Λ_dual s
  unitEps : ‖ε‖ = 1
  uSq : u ^ 2 = ε⁻¹
  unitU : ‖u‖ = 1

/-- Normalized spectral completed L-function `ξ(z) := u * Λ(1 / 2 + i * z)`. -/
def CompletedLSystem.ξ (sys : CompletedLSystem) (z : ℂ) : ℂ :=
  sys.u * sys.Λ (spectralS z)

private lemma unit_ne_zero {w : ℂ} (hw : ‖w‖ = 1) : w ≠ 0 := by
  intro h0
  rw [h0, norm_zero] at hw
  exact zero_ne_one hw

private lemma conj_mul_self_of_norm_eq_one {w : ℂ} (hw : ‖w‖ = 1) :
    starRingEnd ℂ w * w = 1 := by
  have h1 : w * starRingEnd ℂ w = (‖w‖ : ℂ) ^ 2 := Complex.mul_conj' w
  rw [hw] at h1
  norm_num at h1
  rwa [mul_comm] at h1

private lemma conj_eq_inv_of_norm_eq_one {w : ℂ} (hw : ‖w‖ = 1) :
    starRingEnd ℂ w = w⁻¹ :=
  eq_inv_of_mul_eq_one_left (conj_mul_self_of_norm_eq_one hw)

/-- Universal Schwarz reflection identity `ξ^# = ξ`, holding for every `CompletedLSystem`,
including non-self-dual complex Dirichlet characters `χ` and non-self-dual `GL_d` forms. -/
theorem xi_schwarz_reflection_universal (sys : CompletedLSystem) :
    schwarzReflect sys.ξ = sys.ξ := by
  ext z
  simp only [schwarzReflect_apply, CompletedLSystem.ξ, map_mul]
  have hspec : spectralS (starRingEnd ℂ z) = starRingEnd ℂ (1 - spectralS z) := by
    have h := congrArg (starRingEnd ℂ) (starRingEnd_spectralS z)
    simpa only [RingHomCompTriple.comp_apply, RingHom.id_apply] using h
  have hΛ : starRingEnd ℂ (sys.Λ (spectralS (starRingEnd ℂ z))) =
      sys.Λ_dual (1 - spectralS z) := by
    rw [hspec, sys.conjSymm]
  have hε_ne : sys.ε ≠ 0 := unit_ne_zero sys.unitEps
  have hdual : sys.Λ_dual (1 - spectralS z) = sys.ε⁻¹ * sys.Λ (spectralS z) := by
    have hfe := sys.funcEq (spectralS z)
    exact (eq_inv_mul_iff_mul_eq₀ hε_ne).mpr hfe.symm
  rw [hΛ, hdual, ← sys.uSq]
  have hu : starRingEnd ℂ sys.u * sys.u = 1 := conj_mul_self_of_norm_eq_one sys.unitU
  calc
    starRingEnd ℂ sys.u * (sys.u ^ 2 * sys.Λ (spectralS z))
      = (starRingEnd ℂ sys.u * sys.u) * sys.u * sys.Λ (spectralS z) := by ring
    _ = 1 * sys.u * sys.Λ (spectralS z) := by rw [hu]
    _ = sys.u * sys.Λ (spectralS z) := by ring

/-- Universal reality on `ℝ`: `(sys.ξ x).im = 0` for all `x : ℝ`. -/
theorem xi_real_on_real (sys : CompletedLSystem) (x : ℝ) : (sys.ξ x).im = 0 :=
  im_eq_zero_of_schwarzReflect_eq (xi_schwarz_reflection_universal sys) x

/-- Conjugate pairing of zeros: `ξ(z) = 0 ↔ ξ(conj z) = 0`. -/
theorem xi_zero_conj_pairing (sys : CompletedLSystem) (z : ℂ) :
    sys.ξ z = 0 ↔ sys.ξ (starRingEnd ℂ z) = 0 := by
  have h : starRingEnd ℂ (sys.ξ (starRingEnd ℂ z)) = sys.ξ z :=
    congrFun (xi_schwarz_reflection_universal sys) z
  rw [← h, map_eq_zero]

/-! ## 2. Dual System, Spectral Asymmetry, and Self-Dual Hadamard Drift -/

/-- Dual completed L-system `(Λ_dual, Λ, ε⁻¹, conj u)`. -/
def CompletedLSystem.dual (sys : CompletedLSystem) : CompletedLSystem where
  Λ := sys.Λ_dual
  Λ_dual := sys.Λ
  ε := sys.ε⁻¹
  u := starRingEnd ℂ sys.u
  funcEq s := by
    have hfe := sys.funcEq (1 - s)
    rw [sub_sub_cancel] at hfe
    exact (eq_inv_mul_iff_mul_eq₀ (unit_ne_zero sys.unitEps)).mpr hfe.symm
  conjSymm s := by
    have hc := congrArg (starRingEnd ℂ) (sys.conjSymm (starRingEnd ℂ s))
    simpa only [RingHomCompTriple.comp_apply, RingHom.id_apply] using hc.symm
  unitEps := by
    rw [norm_inv, sys.unitEps, inv_one]
  uSq := by
    rw [← map_pow, sys.uSq, map_inv₀, conj_eq_inv_of_norm_eq_one sys.unitEps]
  unitU := by
    rw [Complex.norm_conj, sys.unitU]

/-- Reflection `z ↦ -z` exchanges a completed L-system with its dual:
`sys.ξ (-z) = sys.dual.ξ z`. -/
theorem xi_neg_reflection_dual (sys : CompletedLSystem) (z : ℂ) :
    sys.ξ (-z) = sys.dual.ξ z := by
  simp only [CompletedLSystem.ξ, CompletedLSystem.dual]
  rw [← one_sub_spectralS z, sys.funcEq (1 - spectralS z), sub_sub_cancel, ← mul_assoc]
  congr 1
  have hε : sys.ε = (sys.u ^ 2)⁻¹ := by rw [sys.uSq, inv_inv]
  have hu_ne : sys.u ≠ 0 := unit_ne_zero sys.unitU
  rw [hε, sq, mul_inv, ← mul_assoc, mul_inv_cancel₀ hu_ne, one_mul,
    conj_eq_inv_of_norm_eq_one sys.unitU]

/-- For a self-dual system (`Λ_dual = Λ`, `ε = 1`, `u = 1`), `ξ` is even: `ξ(-z) = ξ(z)`. -/
theorem xi_even_of_selfDual (sys : CompletedLSystem)
    (hΛ : sys.Λ_dual = sys.Λ) (hε : sys.ε = 1) (hu : sys.u = 1) (z : ℂ) :
    sys.ξ (-z) = sys.ξ z := by
  simp only [CompletedLSystem.ξ]
  rw [← one_sub_spectralS z, sys.funcEq (1 - spectralS z), hε, one_mul, hΛ, sub_sub_cancel, hu]

/-- An even function differentiable at `0` has zero derivative at `0`
(vanishing of the Hadamard linear drift constant `B_χ = 0` for self-dual characters). -/
theorem even_xi_linear_constant_zero {f : ℂ → ℂ} (heven : ∀ z, f (-z) = f z)
    (hf : DifferentiableAt ℂ f 0) : deriv f 0 = 0 := by
  have hf0 : HasDerivAt f (deriv f 0) (-0) := by
    simpa only [neg_zero] using hf.hasDerivAt
  have hcomp : HasDerivAt (fun z : ℂ => f (-z)) (deriv f 0 * (-1)) 0 :=
    hf0.comp (0 : ℂ) (hasDerivAt_neg' (0 : ℂ))
  have hfun : (fun z : ℂ => f (-z)) = f := funext heven
  rw [hfun] at hcomp
  have hderiv : deriv f 0 = -deriv f 0 := by
    simpa only [mul_neg_one] using hcomp.deriv
  have h2 : (2 : ℂ) * deriv f 0 = 0 := by
    rw [two_mul]
    nth_rw 1 [hderiv]
    exact neg_add_cancel _
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

/-! ## 3. Exact `lsernau/grh-lean` (`Statements.lean`) Definitions and Mathlib Bridges -/

/-- Exact compatibility definition matching `lsernau/grh-lean`'s `Statements.lean`. -/
def RiemannZetaZerosOnLine : Prop :=
  ∀ s : ℂ, riemannZeta s = 0 → (¬∃ n : ℕ, s = -2 * ((n : ℂ) + 1)) → s ≠ 1 → s.re = 1 / 2

/-- Exact compatibility definition matching `lsernau/grh-lean`'s `Statements.lean`. -/
def DirichletLNonvanishingRightOfHalf : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0

/-- Exact compatibility definition matching `lsernau/grh-lean`'s `Statements.lean`. -/
def DirichletLZerosOnLine : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2

/-- Exact compatibility definition matching `lsernau/grh-lean`'s `Statements.lean`. -/
def PrimitiveDirichletLZerosOnLine : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ.IsPrimitive →
    ∀ s : ℂ, 0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2

/-- Symmetry of Mathlib's `completedRiemannZeta` under `s ↦ 1 - s`. -/
theorem completedRiemannZeta_functional_symm (s : ℂ) :
    completedRiemannZeta (1 - s) = completedRiemannZeta s :=
  completedRiemannZeta_one_sub s

private lemma prod_euler_factor_ne_zero {M L : ℕ} (χ : DirichletCharacter ℂ M)
    {s : ℂ} (h_re : s.re ≠ 0) :
    ∏ p ∈ L.primeFactors, (1 - χ p * (p : ℂ) ^ (-s)) ≠ 0 := by
  refine Finset.prod_ne_zero_iff.2 fun p hp_mem h_factor ↦ ?_
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  have hχp : χ p = (p : ℂ) ^ s := by
    rwa [sub_eq_zero, cpow_neg, eq_comm, mul_inv_eq_one₀ (by simp [hp.ne_zero])] at h_factor
  have hχp_ne : χ p ≠ 0 := by
    rw [hχp]
    exact cpow_ne_zero_iff.mpr (Or.inl (Nat.cast_ne_zero.mpr hp.ne_zero))
  have hunit : IsUnit (p : ZMod M) := by
    by_contra hnot
    exact hχp_ne (χ.map_nonunit hnot)
  have hnorm : ‖χ p‖ = 1 := by
    simpa [IsUnit.unit_spec] using χ.unit_norm_eq_one hunit.unit
  have hrpow : (p : ℝ) ^ s.re = (p : ℝ) ^ (0 : ℝ) := by
    rw [Real.rpow_zero, ← hnorm, hχp, Complex.norm_natCast_cpow_of_pos hp.pos]
  exact h_re ((Real.rpow_right_inj (mod_cast hp.pos) (mod_cast hp.ne_one)).1 hrpow)

private lemma gammaFactor_changeLevel {M L : ℕ} (hM : M ∣ L) (ψ : DirichletCharacter ℂ M)
    (s : ℂ) : (changeLevel hM ψ).gammaFactor s = ψ.gammaFactor s := by
  have h_neg_one : changeLevel hM ψ (-1) = ψ (-1) := by
    simpa [hM] using ψ.changeLevel_eq_cast_of_dvd hM (-1)
  rw [gammaFactor, gammaFactor, DirichletCharacter.Even, DirichletCharacter.Even, h_neg_one]

private lemma gammaFactor_eq_zero_or_LFunction_one_sub_eq_zero {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (s : ℂ) (h_re : s.re ≠ 0) (h_ne_one : s ≠ 1)
    (hs : χ.LFunction s = 0) :
    χ.gammaFactor s = 0 ∨ LFunction χ⁻¹ (1 - s) = 0 := by
  let M := χ.conductor
  let hM : M ∣ N := χ.conductor_dvd_level
  let ψ : DirichletCharacter ℂ M := χ.primitiveCharacter
  have : NeZero M := ⟨χ.conductor_ne_zero⟩
  have hψ : IsPrimitive ψ := χ.primitiveCharacter_isPrimitive
  have hψχ : changeLevel hM ψ = χ := χ.changeLevel_primitiveCharacter
  rw [← hψχ] at hs ⊢
  have hL : LFunction ψ s = 0 := by
    rw [LFunction_changeLevel hM ψ (.inr h_ne_one)] at hs
    exact (mul_eq_zero_iff_right (prod_euler_factor_ne_zero ψ h_re)).1 hs
  refine or_iff_not_imp_left.2 fun gamma_ne ↦ ?_
  rw [gammaFactor_changeLevel] at gamma_ne
  have hs_ne_zero : s ≠ 0 := fun h ↦ h_re (by simp [h])
  have hΛ : completedLFunction ψ s = 0 := by
    rw [LFunction_eq_completed_div_gammaFactor ψ s (.inl hs_ne_zero)] at hL
    exact (div_eq_zero_iff.1 hL).resolve_right gamma_ne
  have hψ_inv : IsPrimitive ψ⁻¹ := by
    rwa [isPrimitive_def, conductor_inv, ← isPrimitive_def]
  have hΛ_inv : completedLFunction ψ⁻¹ (1 - s) = 0 := by
    have hfe := hψ_inv.completedLFunction_one_sub s
    rw [inv_inv, hΛ, mul_zero] at hfe
    exact hfe
  have hL_inv : LFunction ψ⁻¹ (1 - s) = 0 := by
    rw [LFunction_eq_completed_div_gammaFactor ψ⁻¹ (1 - s) (.inl (sub_ne_zero.2 h_ne_one.symm)),
      hΛ_inv, zero_div]
  rw [← map_inv, LFunction_changeLevel hM ψ⁻¹ (.inr (by simpa using hs_ne_zero)), hL_inv, zero_mul]

/-- From non-vanishing on `re s > 1/2` to all critical-strip zeros on `re s = 1/2`
(following `lsernau/grh-lean`'s `New.zeros_on_line`). -/
theorem dirichletL_zerosOnLine_of_nonvanishing (h : DirichletLNonvanishingRightOfHalf) :
    DirichletLZerosOnLine := by
  intro N _ χ s h_pos h_lt h_zero
  have hs_ne_zero : s ≠ 0 := fun h0 ↦ by subst h0; simp at h_pos
  have hs0 : 1 - s ≠ 1 := fun h1 ↦ hs_ne_zero (by rw [← sub_sub_cancel 1 s, h1, sub_self])
  have hs1 : s ≠ 1 := fun h1 ↦ by subst h1; simp at h_lt
  have h_gamma : χ.gammaFactor s ≠ 0 := by
    unfold DirichletCharacter.gammaFactor
    split_ifs
    · exact Gammaℝ_ne_zero_of_re_pos h_pos
    · exact Gammaℝ_ne_zero_of_re_pos (by rw [add_re, one_re]; linarith)
  have h_zero' : LFunction χ⁻¹ (1 - s) = 0 :=
    (gammaFactor_eq_zero_or_LFunction_one_sub_eq_zero χ s h_pos.ne' hs1 h_zero).resolve_left
      h_gamma
  have h_le : s.re ≤ 1 / 2 := le_of_not_gt fun hlt ↦ h N χ s hlt (.inr hs1) h_zero
  have h_le' : (1 - s).re ≤ 1 / 2 :=
    le_of_not_gt fun hlt ↦ h N χ⁻¹ (1 - s) hlt (.inr hs0) h_zero'
  rw [sub_re, one_re] at h_le'
  linarith

/-- From Dirichlet non-vanishing on `re s > 1/2` to `RiemannZetaZerosOnLine`
(following `lsernau/grh-lean`'s `New.zeta_zeros_on_line`). -/
theorem riemannZeta_zerosOnLine_of_dirichletNonvanishing (h : DirichletLNonvanishingRightOfHalf) :
    RiemannZetaZerosOnLine := by
  intro s h_zero h_nontriv hs1
  have hs0 : s ≠ 0 := by
    intro h0
    subst h0
    rw [riemannZeta_zero] at h_zero
    norm_num at h_zero
  have h_gamma : Gammaℝ s ≠ 0 := by
    intro h_pole
    rw [Gammaℝ_eq_zero_iff] at h_pole
    obtain ⟨n, hn⟩ := h_pole
    rcases n with _ | m
    · apply hs0
      simpa using hn
    · apply h_nontriv
      refine ⟨m, ?_⟩
      rw [hn]
      push_cast
      ring
  have h_completed : completedRiemannZeta s = 0 := by
    rw [riemannZeta_def_of_ne_zero hs0, div_eq_zero_iff] at h_zero
    exact h_zero.resolve_right h_gamma
  have h_zero' : riemannZeta (1 - s) = 0 := by
    rw [riemannZeta_def_of_ne_zero (sub_ne_zero.2 hs1.symm), completedRiemannZeta_one_sub,
      h_completed, zero_div]
  have h_le (w : ℂ) (hw1 : w ≠ 1) (hw : riemannZeta w = 0) : w.re ≤ 1 / 2 := by
    refine le_of_not_gt fun hlt ↦ ?_
    have hL : LFunction (1 : DirichletCharacter ℂ 1) w = 0 := by
      simpa [LFunction_modOne_eq] using hw
    exact h 1 1 w hlt (.inr hw1) hL
  have h_upper : s.re ≤ 1 / 2 := h_le s hs1 h_zero
  have h_lower : (1 - s).re ≤ 1 / 2 :=
    h_le (1 - s) (fun h1 ↦ hs0 (by rw [← sub_sub_cancel 1 s, h1, sub_self])) h_zero'
  rw [sub_re, one_re] at h_lower
  linarith

/-- Equivalence between Mathlib's `RiemannHypothesis` and `lsernau/grh-lean`'s
`RiemannZetaZerosOnLine`. -/
theorem riemannHypothesis_iff_riemannZetaZerosOnLine :
    RiemannHypothesis ↔ RiemannZetaZerosOnLine :=
  ⟨fun h s hs h_nontriv hs1 ↦ h s hs h_nontriv hs1,
   fun h s hs h_nontriv hs1 ↦ h s hs h_nontriv hs1⟩

/-- Equivalence between Mathlib's `RiemannHypothesis` and reality of all nontrivial
spectral zeros `z` (`z.im = 0` under `s = 1 / 2 + I * z`). -/
theorem riemannHypothesis_iff_spectral_zeros_real :
    RiemannHypothesis ↔
      ∀ z : ℂ, riemannZeta (spectralS z) = 0 →
        (¬∃ n : ℕ, spectralS z = -2 * ((n : ℂ) + 1)) → spectralS z ≠ 1 → z.im = 0 := by
  rw [riemannHypothesis_iff_riemannZetaZerosOnLine]
  constructor
  · intro h z hz hnt h1
    exact (spectralS_re_eq_half_iff z).mp (h (spectralS z) hz hnt h1)
  · intro h s hs hnt h1
    have hsz : spectralS (spectralZ s) = s := spectralS_spectralZ s
    have hz : (spectralZ s).im = 0 := by
      refine h (spectralZ s) ?_ ?_ ?_
      · rwa [hsz]
      · rwa [hsz]
      · rwa [hsz]
    exact (spectralZ_im_eq_zero_iff s).mp hz

/-- Primitive Dirichlet GRH is a direct special case of `DirichletLZerosOnLine`. -/
theorem primitiveDirichletLZerosOnLine_of_dirichletLZerosOnLine (h : DirichletLZerosOnLine) :
    PrimitiveDirichletLZerosOnLine :=
  fun N _ χ _ s h0 h1 hz ↦ h N χ s h0 h1 hz

/-- Equivalence between `DirichletLZerosOnLine` and reality of all critical-strip
spectral zeros `|z.im| < 1 / 2` of `L(spectralS z, χ)`. -/
theorem dirichlet_critStrip_spectral_zeros_real_iff :
    DirichletLZerosOnLine ↔
      ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (z : ℂ),
        |z.im| < 1 / 2 → DirichletCharacter.LFunction χ (spectralS z) = 0 → z.im = 0 := by
  constructor
  · intro h N _ χ z hstrip hz
    obtain ⟨h0, h1⟩ := (spectralS_criticalStrip_iff z).mpr hstrip
    exact (spectralS_re_eq_half_iff z).mp (h N χ (spectralS z) h0 h1 hz)
  · intro h N _ χ s h0 h1 hs
    have hsz : spectralS (spectralZ s) = s := spectralS_spectralZ s
    have hstrip : |(spectralZ s).im| < 1 / 2 :=
      (spectralS_criticalStrip_iff (spectralZ s)).mp ⟨by rwa [hsz], by rwa [hsz]⟩
    have hz : (spectralZ s).im = 0 := h N χ (spectralZ s) hstrip (by rwa [hsz])
    exact (spectralZ_im_eq_zero_iff s).mp hz

end HilbertPolyaAlpoge

end
