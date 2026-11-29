module

public import HilbertPolyaAlpoge.CoreDefs
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.Deriv.Support
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

@[expose] public section

/-!
# Kreĭn-Ghost Elimination & Lax-Phillips Defect (`HilbertPolyaAlpoge.KreinGhostElimination`)

Formalizes Section 3 / HP-II ("Why RH Holds: Kreĭn-Ghost Elimination by the Unitary
Theta-Lift Intertwiner") matching the conventions of `HilbertPolyaAlpoge.CoreDefs`:
1. Purely arithmetic Kreĭn unitarity and symmetry on `ℝ → ℂ` (`convStar_translate`,
   `convStar_dilationGen_symm`).
2. Abstract Kreĭn eigenvalue ghost dichotomy (`krein_eigenvalue_ghost_dichotomy`) and the
   exact 2D Minkowski `(+, -)` boost plane (`B_mink`, `u_plus`, `u_minus`, `H_pair`, `U_pair`).
3. Explicit odd wavepacket negative-norm exponential blow-up (`ghostWaveFn`, `I_ghost`,
   `I_ghost_eq_two_mul`, `I_ghost_pos`, `offLine_pair_ghost_neg`, `I_ghost_exp_lower`).
4. 3-fold integration-by-parts power cancellation (`ibp_rpow_cancellation`,
   `ibp_threefold_phi_deriv3`) and causal Rallis-Theta ghost elimination without Landau's
   argument (`causal_rallis_theta_ghost_elimination`, `causal_critical_line_of_rallis_theta_cap`).
5. Companion `L²((0, ∞))` Lax-Phillips defect characterization (`lpDefectMode`,
   `lpDefectMode_l2_normSq`, `lpDefectMode_shift`, `mellin_tail_eval`,
   `coprime_two_three_euler_factor_ne_zero`).
-/

noncomputable section

open Complex MeasureTheory Filter

namespace HilbertPolyaAlpoge

/-! ## 1. Purely Arithmetic Kreĭn Symmetry & Unitarity on `ℝ → ℂ` -/

/-- Arithmetic Kreĭn convolution pairing `(h₁ * h₂^*)(x) = ∫ y, h₁ y * conj (h₂ (y - x))`. -/
def convStar (h₁ h₂ : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∫ y : ℝ, h₁ y * starRingEnd ℂ (h₂ (y - x))

theorem convStar_eq_integral_invol (h₁ h₂ : ℝ → ℂ) (x : ℝ) :
    convStar h₁ h₂ x = ∫ y : ℝ, h₁ y * invol h₂ (x - y) := by
  simp only [convStar, invol_apply, neg_sub]

/-- Unconditional Kreĭn-unitarity of translations `(U_t h)(x) = h(x - t)`. -/
theorem convStar_translate (t : ℝ) (h₁ h₂ : ℝ → ℂ) :
    convStar (translate t h₁) (translate t h₂) = convStar h₁ h₂ := by
  ext x
  simp only [convStar, translate_apply]
  have hsub : (fun y : ℝ => h₁ (y - t) * starRingEnd ℂ (h₂ (y - x - t))) =
      (fun y : ℝ => (fun u : ℝ => h₁ u * starRingEnd ℂ (h₂ (u - x))) (y - t)) := by
    ext y
    dsimp only
    rw [sub_right_comm]
  rw [hsub]
  exact MeasureTheory.integral_sub_right_eq_self
    (fun u : ℝ => h₁ u * starRingEnd ℂ (h₂ (u - x))) t

/-- Purely arithmetic Kreĭn symmetry of `D_χ = +i d/dx` for compactly supported `C¹` functions. -/
theorem convStar_dilationGen_symm
    {h₁ h₂ : ℝ → ℂ} (h₁_supp : HasCompactSupport h₁) (h₁_c1 : ContDiff ℝ 1 h₁)
    (h₂_supp : HasCompactSupport h₂) (h₂_c1 : ContDiff ℝ 1 h₂) :
    convStar (dilationGen h₁) h₂ = convStar h₁ (dilationGen h₂) := by
  have _ := h₂_supp
  ext x
  let v : ℝ → ℂ := fun y => starRingEnd ℂ (h₂ (y - x))
  let v' : ℝ → ℂ := fun y => starRingEnd ℂ (deriv h₂ (y - x))
  have h₁_diff : Differentiable ℝ h₁ := h₁_c1.differentiable one_ne_zero
  have h₂_diff : Differentiable ℝ h₂ := h₂_c1.differentiable one_ne_zero
  have h₁_cont : Continuous h₁ := h₁_c1.continuous
  have h₁'_cont : Continuous (deriv h₁) := h₁_c1.continuous_deriv le_rfl
  have h₂_cont : Continuous h₂ := h₂_c1.continuous
  have h₂'_cont : Continuous (deriv h₂) := h₂_c1.continuous_deriv le_rfl
  have hv_cont : Continuous v :=
    continuous_star.comp (h₂_cont.comp (continuous_id.sub continuous_const))
  have hv'_cont : Continuous v' :=
    continuous_star.comp (h₂'_cont.comp (continuous_id.sub continuous_const))
  have hu : ∀ y ∈ tsupport v, HasDerivAt h₁ (deriv h₁ y) y :=
    fun y _ => (h₁_diff y).hasDerivAt
  have hv : ∀ y ∈ tsupport h₁, HasDerivAt v (v' y) y := by
    intro y _
    have hlin : HasDerivAt (fun t : ℝ => t - x) 1 y := (hasDerivAt_id y).sub_const x
    have hcomp : HasDerivAt (fun t : ℝ => h₂ (t - x)) (deriv h₂ (y - x)) y := by
      simpa [Function.comp_def] using (h₂_diff (y - x)).hasDerivAt.scomp y hlin
    simpa [v, v', Complex.star_def] using hcomp.star
  have huv' : Integrable (h₁ * v') :=
    (h₁_cont.mul hv'_cont).integrable_of_hasCompactSupport h₁_supp.mul_right
  have hu'v : Integrable (deriv h₁ * v) :=
    (h₁'_cont.mul hv_cont).integrable_of_hasCompactSupport h₁_supp.deriv.mul_right
  have huv : Integrable (h₁ * v) :=
    (h₁_cont.mul hv_cont).integrable_of_hasCompactSupport h₁_supp.mul_right
  have hibp :=
    MeasureTheory.integral_mul_deriv_eq_deriv_mul_of_integrable hu hv huv' hu'v huv
  have hibp' : (∫ y : ℝ, deriv h₁ y * v y) = - ∫ y : ℝ, h₁ y * v' y := by
    rw [hibp, neg_neg]
  calc
    convStar (dilationGen h₁) h₂ x
        = ∫ y : ℝ, Complex.I * (deriv h₁ y * v y) := by
          simp only [convStar, dilationGen, v, mul_assoc]
    _ = Complex.I * ∫ y : ℝ, deriv h₁ y * v y := by
          rw [MeasureTheory.integral_const_mul]
    _ = Complex.I * (- ∫ y : ℝ, h₁ y * v' y) := by rw [hibp']
    _ = (-Complex.I) * ∫ y : ℝ, h₁ y * v' y := by ring
    _ = ∫ y : ℝ, (-Complex.I) * (h₁ y * v' y) := by
          rw [MeasureTheory.integral_const_mul]
    _ = convStar h₁ (dilationGen h₂) x := by
          refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
          simp only [dilationGen, v', map_mul, Complex.conj_I]
          ring

/-! ## 2. Kreĭn Eigenvalue Ghost Dichotomy & 2D Minkowski `(+, -)` Boost Plane -/

/-- For a `B`-symmetric operator `H`, every eigenpair `H ψ = z • ψ` satisfies
`(z - conj z) * B ψ ψ = 0`. -/
theorem krein_eigenvalue_ghost_eq
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (B : V → V → ℂ)
    (B_smul_left : ∀ (c : ℂ) (u v : V), B (c • u) v = c * B u v)
    (B_conj_symm : ∀ u v : V, starRingEnd ℂ (B u v) = B v u)
    (H : V →ₗ[ℂ] V)
    (H_symm : ∀ u v : V, B (H u) v = B u (H v))
    {ψ : V} {z : ℂ} (hψ : H ψ = z • ψ) :
    (z - starRingEnd ℂ z) * B ψ ψ = 0 := by
  have h_smul_right : ∀ (c : ℂ) (u v : V), B u (c • v) = starRingEnd ℂ c * B u v := by
    intro c u v
    calc
      B u (c • v) = starRingEnd ℂ (B (c • v) u) := (B_conj_symm (c • v) u).symm
      _ = starRingEnd ℂ (c * B v u) := by rw [B_smul_left]
      _ = starRingEnd ℂ c * starRingEnd ℂ (B v u) := map_mul _ _ _
      _ = starRingEnd ℂ c * B u v := by rw [B_conj_symm]
  have h1 : z * B ψ ψ = B (H ψ) ψ := by
    rw [hψ, B_smul_left]
  have h2 : B (H ψ) ψ = starRingEnd ℂ z * B ψ ψ := by
    rw [H_symm, hψ, h_smul_right]
  have h3 : z * B ψ ψ = starRingEnd ℂ z * B ψ ψ := h1.trans h2
  calc
    (z - starRingEnd ℂ z) * B ψ ψ = z * B ψ ψ - starRingEnd ℂ z * B ψ ψ := sub_mul _ _ _
    _ = 0 := sub_eq_zero.mpr h3

/-- **Exact Off-Line Ghost Dichotomy**: any off-line eigenvector (`z.im ≠ 0`) of a
Kreĭn-symmetric operator is an isotropic null vector (`B ψ ψ = 0`). -/
theorem krein_eigenvalue_ghost_dichotomy
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (B : V → V → ℂ)
    (B_smul_left : ∀ (c : ℂ) (u v : V), B (c • u) v = c * B u v)
    (B_conj_symm : ∀ u v : V, starRingEnd ℂ (B u v) = B v u)
    (H : V →ₗ[ℂ] V)
    (H_symm : ∀ u v : V, B (H u) v = B u (H v))
    {ψ : V} {z : ℂ} (hψ : H ψ = z • ψ) (him : z.im ≠ 0) :
    B ψ ψ = 0 := by
  have heq := krein_eigenvalue_ghost_eq B B_smul_left B_conj_symm H H_symm hψ
  have hne : z - starRingEnd ℂ z ≠ 0 := by
    intro h0
    apply him
    exact Complex.conj_eq_iff_im.mp (sub_eq_zero.mp h0).symm
  exact (mul_eq_zero.mp heq).resolve_left hne

/-- Hyperbolic Kreĭn pairing `B_mink a b = a₁ conj(b₂) + a₂ conj(b₁)` on the 2D off-line
mode space `ℂ × ℂ` in eigenbasis `(ψ_+, ψ_-)`. -/
def B_mink (a b : ℂ × ℂ) : ℂ :=
  a.1 * starRingEnd ℂ b.2 + a.2 * starRingEnd ℂ b.1

theorem B_mink_smul_left (c : ℂ) (a b : ℂ × ℂ) :
    B_mink (c • a) b = c * B_mink a b := by
  simp only [B_mink, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

theorem B_mink_conj_symm (a b : ℂ × ℂ) :
    starRingEnd ℂ (B_mink a b) = B_mink b a := by
  simp only [B_mink, map_add, map_mul, Complex.conj_conj]
  ring

/-- Positive-signature basis vector `u_+ = (ψ_+ + ψ_-) / √2`. -/
def u_plus : ℂ × ℂ :=
  (((1 / Real.sqrt 2 : ℝ) : ℂ), ((1 / Real.sqrt 2 : ℝ) : ℂ))

/-- Negative-signature basis vector `u_- = (ψ_+ - ψ_-) / √2`. -/
def u_minus : ℂ × ℂ :=
  (((1 / Real.sqrt 2 : ℝ) : ℂ), -((1 / Real.sqrt 2 : ℝ) : ℂ))

/-- Off-line pair action `H_pair` on `ℂ × ℂ` with eigenvalues `γ₀ ± i δ₀`. -/
def H_pair (γ₀ δ₀ : ℝ) (a : ℂ × ℂ) : ℂ × ℂ :=
  (((γ₀ : ℂ) + Complex.I * δ₀) * a.1, ((γ₀ : ℂ) - Complex.I * δ₀) * a.2)

/-- Linear-map packaging of `H_pair`. -/
def H_pairₗ (γ₀ δ₀ : ℝ) : (ℂ × ℂ) →ₗ[ℂ] (ℂ × ℂ) where
  toFun := H_pair γ₀ δ₀
  map_add' a b := by
    ext <;> simp [H_pair, mul_add]
  map_smul' c a := by
    ext <;> simp [H_pair] <;> ring

/-- Unitary Kreĭn boost group `U_pair γ₀ δ₀ t` generated by `H_pair`. -/
def U_pair (γ₀ δ₀ t : ℝ) (a : ℂ × ℂ) : ℂ × ℂ :=
  (Complex.exp (Complex.I * ((γ₀ : ℂ) + Complex.I * δ₀) * t) * a.1,
   Complex.exp (Complex.I * ((γ₀ : ℂ) - Complex.I * δ₀) * t) * a.2)

private lemma inv_sqrt_two_sq : ((1 / Real.sqrt 2 : ℝ) : ℂ) ^ 2 = (1 / 2 : ℂ) := by
  have hsq : (1 / Real.sqrt 2 : ℝ) ^ 2 = 1 / 2 := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  calc
    ((1 / Real.sqrt 2 : ℝ) : ℂ) ^ 2 = (((1 / Real.sqrt 2 : ℝ) ^ 2 : ℝ) : ℂ) := by
      push_cast; rfl
    _ = (1 / 2 : ℂ) := by rw [hsq]; push_cast; rfl

theorem B_mink_u_plus : B_mink u_plus u_plus = 1 := by
  simp only [B_mink, u_plus, Complex.conj_ofReal]
  have h1 : (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) = (1 / 2 : ℂ) := by
    rw [← sq, inv_sqrt_two_sq]
  rw [h1]
  norm_num

theorem B_mink_u_minus : B_mink u_minus u_minus = -1 := by
  simp only [B_mink, u_minus, map_neg, Complex.conj_ofReal]
  have h1 : (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) = (1 / 2 : ℂ) := by
    rw [← sq, inv_sqrt_two_sq]
  calc
    ((1 / Real.sqrt 2 : ℝ) : ℂ) * -((1 / Real.sqrt 2 : ℝ) : ℂ) +
        -((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)
        = -(((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) -
            (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) := by ring
    _ = -(1 / 2 : ℂ) - (1 / 2 : ℂ) := by rw [h1]
    _ = -1 := by norm_num

theorem B_mink_u_plus_u_minus : B_mink u_plus u_minus = 0 := by
  simp only [B_mink, u_plus, u_minus, map_neg, Complex.conj_ofReal]
  ring

theorem H_pair_B_mink_symm (γ₀ δ₀ : ℝ) (a b : ℂ × ℂ) :
    B_mink (H_pair γ₀ δ₀ a) b = B_mink a (H_pair γ₀ δ₀ b) := by
  simp only [B_mink, H_pair, map_add, map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I]
  ring

theorem H_pair_u_plus (γ₀ δ₀ : ℝ) :
    H_pair γ₀ δ₀ u_plus = (γ₀ : ℂ) • u_plus + (Complex.I * (δ₀ : ℂ)) • u_minus := by
  ext <;> simp [H_pair, u_plus, u_minus] <;> ring

theorem H_pair_u_minus (γ₀ δ₀ : ℝ) :
    H_pair γ₀ δ₀ u_minus = (γ₀ : ℂ) • u_minus + (Complex.I * (δ₀ : ℂ)) • u_plus := by
  ext <;> simp [H_pair, u_plus, u_minus] <;> ring

theorem H_pair_null_plus (γ₀ δ₀ : ℝ) (hδ : δ₀ ≠ 0) :
    B_mink (1, 0) (1, 0) = 0 := by
  have heig : H_pairₗ γ₀ δ₀ (1, 0) = ((γ₀ : ℂ) + Complex.I * δ₀) • (1, 0) := by
    ext <;> simp [H_pairₗ, H_pair]
  have him : (((γ₀ : ℂ) + Complex.I * δ₀)).im ≠ 0 := by
    simpa using hδ
  exact krein_eigenvalue_ghost_dichotomy B_mink B_mink_smul_left B_mink_conj_symm
    (H_pairₗ γ₀ δ₀) (H_pair_B_mink_symm γ₀ δ₀) heig him

theorem H_pair_null_minus (γ₀ δ₀ : ℝ) (hδ : δ₀ ≠ 0) :
    B_mink (0, 1) (0, 1) = 0 := by
  have heig : H_pairₗ γ₀ δ₀ (0, 1) = ((γ₀ : ℂ) - Complex.I * δ₀) • (0, 1) := by
    ext <;> simp [H_pairₗ, H_pair]
  have him : (((γ₀ : ℂ) - Complex.I * δ₀)).im ≠ 0 := by
    simpa using neg_ne_zero.mpr hδ
  exact krein_eigenvalue_ghost_dichotomy B_mink B_mink_smul_left B_mink_conj_symm
    (H_pairₗ γ₀ δ₀) (H_pair_B_mink_symm γ₀ δ₀) heig him

theorem U_pair_B_mink_unitary (γ₀ δ₀ t : ℝ) (a b : ℂ × ℂ) :
    B_mink (U_pair γ₀ δ₀ t a) (U_pair γ₀ δ₀ t b) = B_mink a b := by
  simp only [B_mink, U_pair, map_mul]
  have h1 : Complex.exp (Complex.I * ((γ₀ : ℂ) + Complex.I * δ₀) * t) *
      (starRingEnd ℂ) (Complex.exp (Complex.I * ((γ₀ : ℂ) - Complex.I * δ₀) * t)) = 1 := by
    rw [← Complex.exp_conj, ← Complex.exp_add]
    have hexp : Complex.I * ((γ₀ : ℂ) + Complex.I * δ₀) * t +
        (starRingEnd ℂ) (Complex.I * ((γ₀ : ℂ) - Complex.I * δ₀) * t) = 0 := by
      simp only [map_mul, map_sub, Complex.conj_ofReal, Complex.conj_I]
      ring_nf
    rw [hexp, Complex.exp_zero]
  have h2 : Complex.exp (Complex.I * ((γ₀ : ℂ) - Complex.I * δ₀) * t) *
      (starRingEnd ℂ) (Complex.exp (Complex.I * ((γ₀ : ℂ) + Complex.I * δ₀) * t)) = 1 := by
    rw [← Complex.exp_conj, ← Complex.exp_add]
    have hexp : Complex.I * ((γ₀ : ℂ) - Complex.I * δ₀) * t +
        (starRingEnd ℂ) (Complex.I * ((γ₀ : ℂ) + Complex.I * δ₀) * t) = 0 := by
      simp only [map_mul, map_add, Complex.conj_ofReal, Complex.conj_I]
      ring_nf
    rw [hexp, Complex.exp_zero]
  calc
    Complex.exp (Complex.I * ((γ₀ : ℂ) + Complex.I * δ₀) * t) * a.1 *
          ((starRingEnd ℂ) (Complex.exp (Complex.I * ((γ₀ : ℂ) - Complex.I * δ₀) * t)) *
            (starRingEnd ℂ) b.2) +
        Complex.exp (Complex.I * ((γ₀ : ℂ) - Complex.I * δ₀) * t) * a.2 *
          ((starRingEnd ℂ) (Complex.exp (Complex.I * ((γ₀ : ℂ) + Complex.I * δ₀) * t)) *
            (starRingEnd ℂ) b.1)
        = (Complex.exp (Complex.I * ((γ₀ : ℂ) + Complex.I * δ₀) * t) *
            (starRingEnd ℂ) (Complex.exp (Complex.I * ((γ₀ : ℂ) - Complex.I * δ₀) * t))) *
            (a.1 * (starRingEnd ℂ) b.2) +
          (Complex.exp (Complex.I * ((γ₀ : ℂ) - Complex.I * δ₀) * t) *
            (starRingEnd ℂ) (Complex.exp (Complex.I * ((γ₀ : ℂ) + Complex.I * δ₀) * t))) *
            (a.2 * (starRingEnd ℂ) b.1) := by ring
    _ = B_mink a b := by rw [h1, h2, one_mul, one_mul]; rfl

theorem U_pair_u_plus_boost (γ₀ δ₀ t : ℝ) :
    U_pair γ₀ δ₀ t u_plus =
      Complex.exp (Complex.I * (γ₀ : ℂ) * t) •
        (((Real.cosh (δ₀ * t) : ℝ) : ℂ) • u_plus -
         ((Real.sinh (δ₀ * t) : ℝ) : ℂ) • u_minus) := by
  have hminus : ((Real.cosh (δ₀ * t) - Real.sinh (δ₀ * t) : ℝ) : ℂ) =
      Complex.exp ((-(δ₀ * t) : ℝ) : ℂ) := by
    rw [Real.cosh_sub_sinh]
    exact Complex.ofReal_exp (-(δ₀ * t))
  have hplus : ((Real.cosh (δ₀ * t) + Real.sinh (δ₀ * t) : ℝ) : ℂ) =
      Complex.exp ((δ₀ * t : ℝ) : ℂ) := by
    rw [Real.cosh_add_sinh]
    exact Complex.ofReal_exp (δ₀ * t)
  ext
  · simp only [U_pair, u_plus, u_minus, Prod.smul_fst, Prod.fst_sub, smul_eq_mul]
    have hpow1 : Complex.I * ((γ₀ : ℂ) + Complex.I * δ₀) * t =
        Complex.I * (γ₀ : ℂ) * t + ((-(δ₀ * t) : ℝ) : ℂ) := by
      push_cast
      ring_nf
      rw [Complex.I_sq]
      ring
    rw [hpow1, Complex.exp_add]
    calc
      Complex.exp (Complex.I * (γ₀ : ℂ) * t) * Complex.exp ((-(δ₀ * t) : ℝ) : ℂ) *
          ((1 / Real.sqrt 2 : ℝ) : ℂ)
          = Complex.exp (Complex.I * (γ₀ : ℂ) * t) *
              (((Real.cosh (δ₀ * t) - Real.sinh (δ₀ * t) : ℝ) : ℂ) *
                ((1 / Real.sqrt 2 : ℝ) : ℂ)) := by rw [hminus]; ring
      _ = Complex.exp (Complex.I * (γ₀ : ℂ) * t) *
            ((Real.cosh (δ₀ * t) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) -
              (Real.sinh (δ₀ * t) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) := by push_cast; ring
  · simp only [U_pair, u_plus, u_minus, Prod.smul_snd, Prod.snd_sub, smul_eq_mul]
    have hpow2 : Complex.I * ((γ₀ : ℂ) - Complex.I * δ₀) * t =
        Complex.I * (γ₀ : ℂ) * t + ((δ₀ * t : ℝ) : ℂ) := by
      push_cast
      ring_nf
      rw [Complex.I_sq]
      ring
    rw [hpow2, Complex.exp_add]
    calc
      Complex.exp (Complex.I * (γ₀ : ℂ) * t) * Complex.exp ((δ₀ * t : ℝ) : ℂ) *
          ((1 / Real.sqrt 2 : ℝ) : ℂ)
          = Complex.exp (Complex.I * (γ₀ : ℂ) * t) *
              (((Real.cosh (δ₀ * t) + Real.sinh (δ₀ * t) : ℝ) : ℂ) *
                ((1 / Real.sqrt 2 : ℝ) : ℂ)) := by rw [hplus]; ring
      _ = Complex.exp (Complex.I * (γ₀ : ℂ) * t) *
            ((Real.cosh (δ₀ * t) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) -
              (Real.sinh (δ₀ * t) : ℂ) * -((1 / Real.sqrt 2 : ℝ) : ℂ)) := by push_cast; ring

theorem U_pair_u_plus_normSq (γ₀ δ₀ t : ℝ) :
    ‖(U_pair γ₀ δ₀ t u_plus).1‖ ^ 2 + ‖(U_pair γ₀ δ₀ t u_plus).2‖ ^ 2 =
      Real.cosh (2 * δ₀ * t) := by
  simp only [U_pair, u_plus, norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs]
  have hre1 : (Complex.I * ((γ₀ : ℂ) + Complex.I * δ₀) * t).re = -(δ₀ * t) := by
    simp [Complex.mul_re, Complex.mul_im]
  have hre2 : (Complex.I * ((γ₀ : ℂ) - Complex.I * δ₀) * t).re = δ₀ * t := by
    simp [Complex.mul_re, Complex.mul_im]
  have hsq : |1 / Real.sqrt 2| ^ 2 = 1 / 2 := by
    rw [sq_abs, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  rw [hre1, hre2, mul_pow, mul_pow, hsq, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
  rw [Real.cosh_eq]
  have he1 : ((2 : ℕ) : ℝ) * -(δ₀ * t) = -(2 * δ₀ * t) := by push_cast; ring
  have he2 : ((2 : ℕ) : ℝ) * (δ₀ * t) = 2 * δ₀ * t := by push_cast; ring
  rw [he1, he2]
  ring

theorem exp_div_two_le_cosh (δ₀ t : ℝ) :
    Real.exp (2 * δ₀ * |t|) / 2 ≤ Real.cosh (2 * δ₀ * t) := by
  rw [Real.cosh_eq]
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht]
    have hpos : 0 ≤ Real.exp (-(2 * δ₀ * t)) := (Real.exp_pos _).le
    linarith
  · rw [abs_of_nonpos ht]
    have hpos : 0 ≤ Real.exp (2 * δ₀ * t) := (Real.exp_pos _).le
    have hmul : 2 * δ₀ * -t = -(2 * δ₀ * t) := by ring
    rw [hmul]
    linarith

/-! ## 3. Explicit Odd Wavepacket Negative-Norm Exponential Blow-Up -/

/-- Odd polynomial envelope `φ_odd(u) = u (1 - 4 u²)⁴` supported on `[-1/2, 1/2]`. -/
def ghostWaveFn (u : ℝ) : ℝ := u * (1 - 4 * u ^ 2) ^ 4

/-- Odd wavepacket Laplace integral `I(α) = ∫_{-1/2}^{1/2} u(1 - 4u²)⁴ sinh(α u) du`. -/
def I_ghost (α : ℝ) : ℝ :=
  ∫ u in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ghostWaveFn u * Real.sinh (α * u)

private lemma ghostWaveFn_neg (u : ℝ) : ghostWaveFn (-u) = -ghostWaveFn u := by
  simp only [ghostWaveFn]
  ring

private lemma ghostIntegrand_even (α u : ℝ) :
    ghostWaveFn (-u) * Real.sinh (α * (-u)) = ghostWaveFn u * Real.sinh (α * u) := by
  rw [ghostWaveFn_neg, mul_neg, Real.sinh_neg]
  ring

theorem I_ghost_eq_two_mul (α : ℝ) :
    I_ghost α = 2 * ∫ u in (0 : ℝ)..(1 / 2 : ℝ), ghostWaveFn u * Real.sinh (α * u) := by
  unfold I_ghost
  let g : ℝ → ℝ := fun u => ghostWaveFn u * Real.sinh (α * u)
  have hg_cont : Continuous g := by
    dsimp [g, ghostWaveFn]
    fun_prop
  have hi1 : IntervalIntegrable g volume (-1 / 2) 0 := hg_cont.intervalIntegrable _ _
  have hi2 : IntervalIntegrable g volume 0 (1 / 2) := hg_cont.intervalIntegrable _ _
  have hsplit : (∫ u in (-1 / 2 : ℝ)..(1 / 2 : ℝ), g u) =
      (∫ u in (-1 / 2 : ℝ)..0, g u) + ∫ u in (0 : ℝ)..(1 / 2 : ℝ), g u :=
    (intervalIntegral.integral_add_adjacent_intervals hi1 hi2).symm
  have hneg : (∫ u in (-1 / 2 : ℝ)..0, g u) = ∫ u in (0 : ℝ)..(1 / 2 : ℝ), g u := by
    have hcomp := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := (1 / 2 : ℝ)) g
    have hev : (fun u : ℝ => g (-u)) = g := funext (ghostIntegrand_even α)
    rw [hev, neg_zero] at hcomp
    simpa [neg_div] using hcomp.symm
  rw [hsplit, hneg]
  ring

private lemma real_sinh_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Real.sinh x := by
  rw [Real.sinh_eq]
  have hexp : Real.exp (-x) ≤ Real.exp x := Real.exp_le_exp.mpr (by linarith)
  linarith

private lemma real_sinh_pos {x : ℝ} (hx : 0 < x) : 0 < Real.sinh x := by
  rw [Real.sinh_eq]
  have hexp : Real.exp (-x) < Real.exp x := Real.exp_lt_exp.mpr (by linarith)
  linarith

theorem I_ghost_pos {α : ℝ} (hα : 0 < α) : 0 < I_ghost α := by
  rw [I_ghost_eq_two_mul]
  apply mul_pos (by norm_num)
  refine intervalIntegral.integral_pos (by norm_num) ?_ ?_ ⟨1 / 4, by constructor <;> norm_num, ?_⟩
  · apply Continuous.continuousOn
    dsimp [ghostWaveFn]
    fun_prop
  · intro u hu
    have hu0 : 0 ≤ u := hu.1.le
    have hu1 : u ≤ 1 / 2 := hu.2
    have hpoly : 0 ≤ 1 - 4 * u ^ 2 := by nlinarith
    have hwave : 0 ≤ ghostWaveFn u := mul_nonneg hu0 (pow_nonneg hpoly 4)
    have hsinh : 0 ≤ Real.sinh (α * u) := real_sinh_nonneg (mul_nonneg hα.le hu0)
    exact mul_nonneg hwave hsinh
  · have hwave : 0 < ghostWaveFn (1 / 4) := by
      norm_num [ghostWaveFn]
    have hsinh : 0 < Real.sinh (α * (1 / 4)) :=
      real_sinh_pos (mul_pos hα (by norm_num))
    exact mul_pos hwave hsinh

theorem offLine_pair_ghost_neg {m₀ : ℕ} (hm : 1 ≤ m₀) {T δ₀ : ℝ}
    (hT : 0 < T) (hδ : 0 < δ₀) :
    -2 * (m₀ : ℝ) * (I_ghost (T * δ₀)) ^ 2 < 0 := by
  have hI : 0 < I_ghost (T * δ₀) := I_ghost_pos (mul_pos hT hδ)
  have hm_pos : (0 : ℝ) < (m₀ : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hm
  nlinarith [sq_pos_of_pos hI]

/-- Explicit odd-envelope carrier wavepacket `h_T(x) = T⁻¹ φ_odd(x / T) e^{-i γ₀ x}` on `[-T/2, T/2]`. -/
def wavepacketHT (T γ₀ x : ℝ) : ℂ :=
  ((T⁻¹ * ghostWaveFn (x / T) : ℝ) : ℂ) * Complex.exp (-Complex.I * (γ₀ : ℂ) * x)

private lemma integral_odd_eq_zero {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_odd : ∀ u : ℝ, f (-u) = -f u) (a : ℝ) :
    ∫ u in (-a)..a, f u = 0 := by
  have hi1 : IntervalIntegrable f volume (-a) 0 := hf_cont.intervalIntegrable _ _
  have hi2 : IntervalIntegrable f volume 0 a := hf_cont.intervalIntegrable _ _
  have hsplit : (∫ u in (-a)..a, f u) = (∫ u in (-a)..0, f u) + ∫ u in (0 : ℝ)..a, f u :=
    (intervalIntegral.integral_add_adjacent_intervals hi1 hi2).symm
  have hneg : (∫ u in (-a)..0, f u) = - ∫ u in (0 : ℝ)..a, f u := by
    have hcomp := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := a) f
    have hfn : (fun u : ℝ => f (-u)) = fun u => -f u := funext hf_odd
    rw [hfn, intervalIntegral.integral_neg, neg_zero] at hcomp
    linarith
  rw [hsplit, hneg, neg_add_cancel]

private lemma I_ghost_neg (α : ℝ) : I_ghost (-α) = -I_ghost α := by
  unfold I_ghost
  have hfn : (fun u : ℝ => ghostWaveFn u * Real.sinh (-α * u)) =
      fun u : ℝ => -(ghostWaveFn u * Real.sinh (α * u)) := by
    ext u
    rw [neg_mul, Real.sinh_neg]
    ring
  rw [hfn, intervalIntegral.integral_neg]

private lemma integral_ghostWaveFn_exp (β : ℝ) :
    ∫ u in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ghostWaveFn u * Real.exp (β * u) = I_ghost β := by
  have hexp : ∀ u : ℝ, ghostWaveFn u * Real.exp (β * u) =
      ghostWaveFn u * Real.cosh (β * u) + ghostWaveFn u * Real.sinh (β * u) := by
    intro u
    rw [← Real.cosh_add_sinh (β * u)]
    ring
  simp_rw [hexp]
  have hc_cont : Continuous (fun u : ℝ => ghostWaveFn u * Real.cosh (β * u)) := by
    dsimp [ghostWaveFn]; fun_prop
  have hs_cont : Continuous (fun u : ℝ => ghostWaveFn u * Real.sinh (β * u)) := by
    dsimp [ghostWaveFn]; fun_prop
  rw [intervalIntegral.integral_add (hc_cont.intervalIntegrable _ _)
    (hs_cont.intervalIntegrable _ _)]
  have hodd : ∫ u in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ghostWaveFn u * Real.cosh (β * u) = 0 := by
    simpa [neg_div] using integral_odd_eq_zero hc_cont (fun u => by
      rw [ghostWaveFn_neg, mul_neg, Real.cosh_neg, neg_mul]) (1 / 2)
  rw [hodd, zero_add]
  rfl

private lemma wavepacketHT_fourier_shift {T : ℝ} (hT : 0 < T) (γ₀ β : ℝ) :
    ∫ x in (-T / 2)..(T / 2),
        wavepacketHT T γ₀ x * Complex.exp ((Complex.I * (γ₀ : ℂ) + (β : ℂ)) * x) =
      ((I_ghost (T * β) : ℝ) : ℂ) := by
  have h_integrand : (fun x : ℝ =>
      wavepacketHT T γ₀ x * Complex.exp ((Complex.I * (γ₀ : ℂ) + (β : ℂ)) * x)) =
      fun x : ℝ => ((T⁻¹ * (ghostWaveFn (x / T) * Real.exp (T * β * (x / T))) : ℝ) : ℂ) := by
    ext x
    simp only [wavepacketHT, mul_assoc, ← Complex.exp_add]
    have hexp : -Complex.I * ((γ₀ : ℂ) * x) + (Complex.I * (γ₀ : ℂ) + (β : ℂ)) * x =
        ((T * β * (x / T) : ℝ) : ℂ) := by
      have hmul : T * β * (x / T) = β * x := by
        calc
          T * β * (x / T) = β * (T * (x / T)) := by ring
          _ = β * x := by rw [mul_div_cancel₀ x hT.ne']
      rw [hmul]
      push_cast
      ring
    rw [hexp, ← Complex.ofReal_exp, ← Complex.ofReal_mul]
    simp only [mul_assoc]
  rw [h_integrand, intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul]
  congr 1
  have hsub := intervalIntegral.integral_comp_div
    (f := fun u : ℝ => ghostWaveFn u * Real.exp (T * β * u)) (a := -T / 2) (b := T / 2) hT.ne'
  have hlo : (-T / 2) / T = -1 / 2 := by
    rw [div_div, mul_comm 2 T, ← div_div, neg_div, div_self hT.ne', neg_div]
  have hhi : (T / 2) / T = 1 / 2 := by
    rw [div_div, mul_comm 2 T, ← div_div, div_self hT.ne']
  rw [hlo, hhi, smul_eq_mul, integral_ghostWaveFn_exp (T * β)] at hsub
  rw [hsub, inv_mul_cancel_left₀ hT.ne']

theorem wavepacketHT_fourier_plus {T : ℝ} (hT : 0 < T) (γ₀ δ₀ : ℝ) :
    ∫ x in (-T / 2)..(T / 2),
        wavepacketHT T γ₀ x * Complex.exp (Complex.I * ((γ₀ : ℂ) + Complex.I * δ₀) * x) =
      -((I_ghost (T * δ₀) : ℝ) : ℂ) := by
  have hexp : (fun x : ℝ =>
      wavepacketHT T γ₀ x * Complex.exp (Complex.I * ((γ₀ : ℂ) + Complex.I * δ₀) * x)) =
      fun x : ℝ =>
        wavepacketHT T γ₀ x * Complex.exp ((Complex.I * (γ₀ : ℂ) + ((-δ₀ : ℝ) : ℂ)) * x) := by
    ext x
    congr 2
    apply Complex.ext
    · simp [Complex.mul_re, Complex.mul_im]
    · simp [Complex.mul_im, Complex.mul_re]
  rw [hexp, wavepacketHT_fourier_shift hT γ₀ (-δ₀)]
  have hneg : T * (-δ₀) = -(T * δ₀) := by ring
  rw [hneg, I_ghost_neg, Complex.ofReal_neg]

theorem wavepacketHT_fourier_minus {T : ℝ} (hT : 0 < T) (γ₀ δ₀ : ℝ) :
    ∫ x in (-T / 2)..(T / 2),
        wavepacketHT T γ₀ x * Complex.exp (Complex.I * ((γ₀ : ℂ) - Complex.I * δ₀) * x) =
      ((I_ghost (T * δ₀) : ℝ) : ℂ) := by
  have hexp : (fun x : ℝ =>
      wavepacketHT T γ₀ x * Complex.exp (Complex.I * ((γ₀ : ℂ) - Complex.I * δ₀) * x)) =
      fun x : ℝ =>
        wavepacketHT T γ₀ x * Complex.exp ((Complex.I * (γ₀ : ℂ) + (δ₀ : ℂ)) * x) := by
    ext x
    congr 2
    apply Complex.ext
    · simp [Complex.mul_re, Complex.mul_im]
    · simp [Complex.mul_im, Complex.mul_re]
  rw [hexp, wavepacketHT_fourier_shift hT γ₀ δ₀]

theorem wavepacketHT_pair_contribution {m₀ : ℕ} {T : ℝ} (hT : 0 < T) (γ₀ δ₀ : ℝ) :
    (m₀ : ℂ) *
        ((∫ x in (-T / 2)..(T / 2),
            wavepacketHT T γ₀ x * Complex.exp (Complex.I * ((γ₀ : ℂ) + Complex.I * δ₀) * x)) *
          starRingEnd ℂ
            (∫ x in (-T / 2)..(T / 2),
              wavepacketHT T γ₀ x * Complex.exp (Complex.I * ((γ₀ : ℂ) - Complex.I * δ₀) * x)) +
         (∫ x in (-T / 2)..(T / 2),
            wavepacketHT T γ₀ x * Complex.exp (Complex.I * ((γ₀ : ℂ) - Complex.I * δ₀) * x)) *
          starRingEnd ℂ
            (∫ x in (-T / 2)..(T / 2),
              wavepacketHT T γ₀ x * Complex.exp (Complex.I * ((γ₀ : ℂ) + Complex.I * δ₀) * x))) =
      ((-2 * (m₀ : ℝ) * (I_ghost (T * δ₀)) ^ 2 : ℝ) : ℂ) := by
  rw [wavepacketHT_fourier_plus hT, wavepacketHT_fourier_minus hT]
  simp only [map_neg, Complex.conj_ofReal]
  push_cast
  ring

/-- Quantitative exponential lower bound on `I_ghost α` for `α ≥ 4`, proved by restricting the
non-negative integral on `[0, 1/2]` to `[1/4, 3/8]`. -/
theorem I_ghost_exp_lower :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ α : ℝ, 4 ≤ α → c₀ * Real.exp (α / 4) ≤ I_ghost α := by
  refine ⟨(1 / 64 : ℝ) * (7 / 16) ^ 4, by positivity, ?_⟩
  intro α hα
  have hα_pos : 0 < α := by linarith
  rw [I_ghost_eq_two_mul]
  let g : ℝ → ℝ := fun u => ghostWaveFn u * Real.sinh (α * u)
  have hg_cont : Continuous g := by
    dsimp [g, ghostWaveFn]
    fun_prop
  have hmono_int :
      (∫ u in (1 / 4 : ℝ)..(3 / 8 : ℝ), g u) ≤ ∫ u in (0 : ℝ)..(1 / 2 : ℝ), g u := by
    refine intervalIntegral.integral_mono_interval (by norm_num) (by norm_num) (by norm_num) ?_
      (hg_cont.intervalIntegrable _ _)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hu0 : 0 ≤ u := hu.1.le
    have hu1 : u ≤ 1 / 2 := hu.2
    have hpoly : 0 ≤ 1 - 4 * u ^ 2 := by nlinarith
    exact mul_nonneg (mul_nonneg hu0 (pow_nonneg hpoly 4))
      (real_sinh_nonneg (mul_nonneg hα_pos.le hu0))
  let c_low : ℝ := (1 / 4 : ℝ) * (7 / 16) ^ 4 * (Real.exp (α / 4) / 4)
  have hpt : ∀ u ∈ Set.Icc (1 / 4 : ℝ) (3 / 8 : ℝ), c_low ≤ g u := by
    intro u hu
    have hu_lo : 1 / 4 ≤ u := hu.1
    have hu_hi : u ≤ 3 / 8 := hu.2
    have hpoly : 7 / 16 ≤ 1 - 4 * u ^ 2 := by nlinarith
    have hpow : (7 / 16 : ℝ) ^ 4 ≤ (1 - 4 * u ^ 2) ^ 4 := by
      gcongr
    have hwave : (1 / 4 : ℝ) * (7 / 16) ^ 4 ≤ ghostWaveFn u := by
      dsimp [ghostWaveFn]
      gcongr
    have hy1 : 1 ≤ α * u := by nlinarith
    have hexp_ge_two : 2 ≤ Real.exp (α * u) := by
      linarith [Real.add_one_le_exp (α * u)]
    have hexp_neg : Real.exp (-(α * u)) ≤ Real.exp (α * u) / 2 := by
      rw [Real.exp_neg]
      have hinv : (Real.exp (α * u))⁻¹ ≤ 1 / 2 := by
        rw [inv_eq_one_div]
        exact one_div_le_one_div_of_le (by norm_num) hexp_ge_two
      linarith
    have hsinh_ge : Real.exp (α / 4) / 4 ≤ Real.sinh (α * u) := by
      have h1 : Real.exp (α * u) / 4 ≤ Real.sinh (α * u) := by
        rw [Real.sinh_eq]
        linarith
      have h2 : α / 4 ≤ α * u := by nlinarith
      have h3 : Real.exp (α / 4) ≤ Real.exp (α * u) := Real.exp_le_exp.mpr h2
      linarith
    dsimp [c_low, g]
    exact mul_le_mul hwave hsinh_ge (by positivity) (by positivity)
  have hconst_int :
      (∫ u in (1 / 4 : ℝ)..(3 / 8 : ℝ), c_low) ≤ ∫ u in (1 / 4 : ℝ)..(3 / 8 : ℝ), g u := by
    refine intervalIntegral.integral_mono_ae_restrict (by norm_num)
      intervalIntegrable_const (hg_cont.intervalIntegrable _ _) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    exact hpt u hu
  have hcalc : (∫ u in (1 / 4 : ℝ)..(3 / 8 : ℝ), c_low) =
      (1 / 8 : ℝ) * ((1 / 4 : ℝ) * (7 / 16) ^ 4 * (Real.exp (α / 4) / 4)) := by
    rw [intervalIntegral.integral_const]
    norm_num [c_low]
  have h_half : (1 / 128 : ℝ) * (7 / 16) ^ 4 * Real.exp (α / 4) ≤
      ∫ u in (0 : ℝ)..(1 / 2 : ℝ), g u := by
    linarith [hconst_int, hmono_int, hcalc]
  linarith [h_half]

/-! ## 4. 3-Fold IBP Cancellation & Causal Ghost Elimination Without Landau -/

/-- Exact power cancellation in the 3-fold Rallis-Theta IBP integrand `φ'''(u) u² E₂(u,χ) du`. -/
theorem ibp_rpow_cancellation {u : ℝ} (hu : 0 < u) :
    u ^ (-7 / 2 : ℝ) * u ^ (2 : ℝ) * u ^ (1 / 2 : ℝ) * u = 1 := by
  calc
    u ^ (-7 / 2 : ℝ) * u ^ (2 : ℝ) * u ^ (1 / 2 : ℝ) * u
        = u ^ (-7 / 2 : ℝ) * u ^ (2 : ℝ) * u ^ (1 / 2 : ℝ) * u ^ (1 : ℝ) := by
          rw [Real.rpow_one]
    _ = u ^ ((-7 / 2 : ℝ) + 2 + 1 / 2 + 1) := by
          rw [← Real.rpow_add hu, ← Real.rpow_add hu, ← Real.rpow_add hu]
    _ = u ^ (0 : ℝ) := by norm_num
    _ = 1 := Real.rpow_zero u

/-- Exact 3rd-derivative chain formula for `φ(u) = u^{-1/2} f(log u)` on `u > 0`. -/
theorem ibp_threefold_phi_deriv3 {f : ℝ → ℝ} {u : ℝ}
    (hu : 0 < u) (hf : ContDiffAt ℝ 3 f (Real.log u)) :
    iteratedDeriv 3 (fun v : ℝ => v ^ (-1 / 2 : ℝ) * f (Real.log v)) u =
      u ^ (-7 / 2 : ℝ) *
        (-(15 / 8 : ℝ) * f (Real.log u) +
         (23 / 4 : ℝ) * deriv f (Real.log u) -
         (9 / 2 : ℝ) * iteratedDeriv 2 f (Real.log u) +
         iteratedDeriv 3 f (Real.log u)) := by
  let g₀ : ℝ → ℝ := fun v => v ^ (-1 / 2 : ℝ) * f (Real.log v)
  let g₁ : ℝ → ℝ := fun v =>
    v ^ (-3 / 2 : ℝ) * (-(1 / 2 : ℝ) * f (Real.log v) + deriv f (Real.log v))
  let g₂ : ℝ → ℝ := fun v =>
    v ^ (-5 / 2 : ℝ) *
      ((3 / 4 : ℝ) * f (Real.log v) - 2 * deriv f (Real.log v) + iteratedDeriv 2 f (Real.log v))
  let g₃ : ℝ → ℝ := fun v =>
    v ^ (-7 / 2 : ℝ) *
      (-(15 / 8 : ℝ) * f (Real.log v) + (23 / 4 : ℝ) * deriv f (Real.log v) -
       (9 / 2 : ℝ) * iteratedDeriv 2 f (Real.log v) + iteratedDeriv 3 f (Real.log v))
  have hf_ev : ∀ᶠ y in nhds (Real.log u), ContDiffAt ℝ 3 f y :=
    hf.eventually (by simp)
  have hlog_ev : ∀ᶠ v in nhds u, ContDiffAt ℝ 3 f (Real.log v) :=
    (Real.continuousAt_log hu.ne').tendsto.eventually hf_ev
  have hpos_ev : ∀ᶠ v in nhds u, 0 < v :=
    isOpen_Ioi.eventually_mem hu
  have h_deriv_01 : ∀ v : ℝ, 0 < v → ContDiffAt ℝ 3 f (Real.log v) → HasDerivAt g₀ (g₁ v) v := by
    intro v hv hfv
    have hpow : HasDerivAt (fun t : ℝ => t ^ (-1 / 2 : ℝ))
        ((-1 / 2 : ℝ) * v ^ ((-1 / 2 : ℝ) - 1)) v := by
      simpa using (hasDerivAt_id v).rpow_const (p := (-1 / 2 : ℝ)) (Or.inl hv.ne')
    have hfd : DifferentiableAt ℝ f (Real.log v) := hfv.differentiableAt (by simp)
    have hflog : HasDerivAt (fun t : ℝ => f (Real.log t)) (deriv f (Real.log v) * v⁻¹) v := by
      simpa [Function.comp_def] using hfd.hasDerivAt.comp v ((hasDerivAt_id v).log hv.ne')
    have hmul := hpow.mul hflog
    have hpow_m32 : v ^ ((-1 / 2 : ℝ) - 1) = v ^ (-3 / 2 : ℝ) := by norm_num
    have hpow_inv : v ^ (-1 / 2 : ℝ) * v⁻¹ = v ^ (-3 / 2 : ℝ) := by
      rw [← Real.rpow_neg_one v, ← Real.rpow_add hv]
      norm_num
    refine hmul.congr_deriv ?_
    calc
      (-1 / 2 : ℝ) * v ^ ((-1 / 2 : ℝ) - 1) * f (Real.log v) +
          v ^ (-1 / 2 : ℝ) * (deriv f (Real.log v) * v⁻¹)
          = (-1 / 2 : ℝ) * v ^ (-3 / 2 : ℝ) * f (Real.log v) +
              (v ^ (-1 / 2 : ℝ) * v⁻¹) * deriv f (Real.log v) := by
                rw [hpow_m32]; ring
      _ = g₁ v := by rw [hpow_inv]; dsimp [g₁]; ring
  have h_deriv_12 : ∀ v : ℝ, 0 < v → ContDiffAt ℝ 3 f (Real.log v) → HasDerivAt g₁ (g₂ v) v := by
    intro v hv hfv
    have hpow : HasDerivAt (fun t : ℝ => t ^ (-3 / 2 : ℝ))
        ((-3 / 2 : ℝ) * v ^ ((-3 / 2 : ℝ) - 1)) v := by
      simpa using (hasDerivAt_id v).rpow_const (p := (-3 / 2 : ℝ)) (Or.inl hv.ne')
    have hfd : DifferentiableAt ℝ f (Real.log v) := hfv.differentiableAt (by simp)
    have hfv1 : ContDiffAt ℝ 2 (deriv f) (Real.log v) :=
      hfv.derivWithin (m := 2) (by norm_num)
    have hfd1 : DifferentiableAt ℝ (deriv f) (Real.log v) := hfv1.differentiableAt (by simp)
    have hlin : HasDerivAt (fun y : ℝ => -(1 / 2 : ℝ) * f y + deriv f y)
        (-(1 / 2 : ℝ) * deriv f (Real.log v) + iteratedDeriv 2 f (Real.log v)) (Real.log v) := by
      have h2 : deriv (deriv f) (Real.log v) = iteratedDeriv 2 f (Real.log v) := by
        simp [iteratedDeriv_succ]
      rw [← h2]
      exact (hfd.hasDerivAt.const_mul _).add hfd1.hasDerivAt
    have hcomp : HasDerivAt (fun t : ℝ => -(1 / 2 : ℝ) * f (Real.log t) + deriv f (Real.log t))
        ((-(1 / 2 : ℝ) * deriv f (Real.log v) + iteratedDeriv 2 f (Real.log v)) * v⁻¹) v := by
      simpa [Function.comp_def] using hlin.comp v ((hasDerivAt_id v).log hv.ne')
    have hmul := hpow.mul hcomp
    have hpow_m52 : v ^ ((-3 / 2 : ℝ) - 1) = v ^ (-5 / 2 : ℝ) := by norm_num
    have hpow_inv : v ^ (-3 / 2 : ℝ) * v⁻¹ = v ^ (-5 / 2 : ℝ) := by
      rw [← Real.rpow_neg_one v, ← Real.rpow_add hv]
      norm_num
    refine hmul.congr_deriv ?_
    calc
      (-3 / 2 : ℝ) * v ^ ((-3 / 2 : ℝ) - 1) *
            (-(1 / 2 : ℝ) * f (Real.log v) + deriv f (Real.log v)) +
          v ^ (-3 / 2 : ℝ) *
            ((-(1 / 2 : ℝ) * deriv f (Real.log v) + iteratedDeriv 2 f (Real.log v)) * v⁻¹)
          = (-3 / 2 : ℝ) * v ^ (-5 / 2 : ℝ) *
              (-(1 / 2 : ℝ) * f (Real.log v) + deriv f (Real.log v)) +
            (v ^ (-3 / 2 : ℝ) * v⁻¹) *
              (-(1 / 2 : ℝ) * deriv f (Real.log v) + iteratedDeriv 2 f (Real.log v)) := by
                rw [hpow_m52]; ring
      _ = g₂ v := by rw [hpow_inv]; dsimp [g₂]; ring
  have h_deriv_23 : HasDerivAt g₂ (g₃ u) u := by
    have hpow : HasDerivAt (fun t : ℝ => t ^ (-5 / 2 : ℝ))
        ((-5 / 2 : ℝ) * u ^ ((-5 / 2 : ℝ) - 1)) u := by
      simpa using (hasDerivAt_id u).rpow_const (p := (-5 / 2 : ℝ)) (Or.inl hu.ne')
    have hfd : DifferentiableAt ℝ f (Real.log u) := hf.differentiableAt (by simp)
    have hf1 : ContDiffAt ℝ 2 (deriv f) (Real.log u) := hf.derivWithin (m := 2) (by norm_num)
    have hfd1 : DifferentiableAt ℝ (deriv f) (Real.log u) := hf1.differentiableAt (by simp)
    have hf2 : ContDiffAt ℝ 1 (iteratedDeriv 2 f) (Real.log u) := by
      have h_eq : iteratedDeriv 2 f = deriv (deriv f) := by
        ext y
        simp [iteratedDeriv_succ]
      rw [h_eq]
      exact hf1.derivWithin (m := 1) (by norm_num)
    have hfd2 : DifferentiableAt ℝ (iteratedDeriv 2 f) (Real.log u) := hf2.differentiableAt (by simp)
    have hlin : HasDerivAt
        (fun y : ℝ => (3 / 4 : ℝ) * f y - 2 * deriv f y + iteratedDeriv 2 f y)
        ((3 / 4 : ℝ) * deriv f (Real.log u) - 2 * iteratedDeriv 2 f (Real.log u) +
          iteratedDeriv 3 f (Real.log u))
        (Real.log u) := by
      have h2 : deriv (deriv f) (Real.log u) = iteratedDeriv 2 f (Real.log u) := by
        simp [iteratedDeriv_succ]
      have h3 : deriv (iteratedDeriv 2 f) (Real.log u) = iteratedDeriv 3 f (Real.log u) := by
        simp [iteratedDeriv_succ]
      rw [← h2, ← h3]
      exact ((hfd.hasDerivAt.const_mul _).sub (hfd1.hasDerivAt.const_mul _)).add hfd2.hasDerivAt
    have hcomp : HasDerivAt
        (fun t : ℝ => (3 / 4 : ℝ) * f (Real.log t) - 2 * deriv f (Real.log t) +
          iteratedDeriv 2 f (Real.log t))
        (((3 / 4 : ℝ) * deriv f (Real.log u) - 2 * iteratedDeriv 2 f (Real.log u) +
          iteratedDeriv 3 f (Real.log u)) * u⁻¹) u := by
      simpa [Function.comp_def] using hlin.comp u ((hasDerivAt_id u).log hu.ne')
    have hmul := hpow.mul hcomp
    have hpow_m72 : u ^ ((-5 / 2 : ℝ) - 1) = u ^ (-7 / 2 : ℝ) := by norm_num
    have hpow_inv : u ^ (-5 / 2 : ℝ) * u⁻¹ = u ^ (-7 / 2 : ℝ) := by
      rw [← Real.rpow_neg_one u, ← Real.rpow_add hu]
      norm_num
    refine hmul.congr_deriv ?_
    calc
      (-5 / 2 : ℝ) * u ^ ((-5 / 2 : ℝ) - 1) *
            ((3 / 4 : ℝ) * f (Real.log u) - 2 * deriv f (Real.log u) +
              iteratedDeriv 2 f (Real.log u)) +
          u ^ (-5 / 2 : ℝ) *
            (((3 / 4 : ℝ) * deriv f (Real.log u) - 2 * iteratedDeriv 2 f (Real.log u) +
              iteratedDeriv 3 f (Real.log u)) * u⁻¹)
          = (-5 / 2 : ℝ) * u ^ (-7 / 2 : ℝ) *
              ((3 / 4 : ℝ) * f (Real.log u) - 2 * deriv f (Real.log u) +
                iteratedDeriv 2 f (Real.log u)) +
            (u ^ (-5 / 2 : ℝ) * u⁻¹) *
              ((3 / 4 : ℝ) * deriv f (Real.log u) - 2 * iteratedDeriv 2 f (Real.log u) +
                iteratedDeriv 3 f (Real.log u)) := by rw [hpow_m72]; ring
      _ = g₃ u := by rw [hpow_inv]; dsimp [g₃]; ring
  have h_dg0_ev : deriv g₀ =ᶠ[nhds u] g₁ := by
    filter_upwards [hpos_ev, hlog_ev] with v hv hfv
    exact (h_deriv_01 v hv hfv).deriv
  have h_dg1_ev : deriv g₁ =ᶠ[nhds u] g₂ := by
    filter_upwards [hpos_ev, hlog_ev] with v hv hfv
    exact (h_deriv_12 v hv hfv).deriv
  have h_ddg0_ev : deriv (deriv g₀) =ᶠ[nhds u] g₂ := by
    filter_upwards [eventually_eventually_nhds.mpr h_dg0_ev, h_dg1_ev] with v hv1 hv2
    have hv1' : deriv g₀ =ᶠ[nhds v] g₁ := hv1
    rw [hv1'.deriv_eq, hv2]
  have h_iter : iteratedDeriv 3 g₀ u = deriv (deriv (deriv g₀)) u := by
    simp [iteratedDeriv_succ]
  rw [h_iter, h_ddg0_ev.deriv_eq, h_deriv_23.deriv]

/-- **Causal Ghost Elimination Theorem (Without Landau's Argument)**:
any off-line zero pair (`δ₀ > 0, m₀ ≥ 1`) violates the Rallis-Theta temperedness cap
`[h_T, h_T] ∈ [-C_cap exp(ε T), C_pos (1 + T)^B - 2 m₀ I(T δ₀)²]` for `0 < ε < δ₀ / 2`. -/
theorem causal_rallis_theta_ghost_elimination
    {δ₀ : ℝ} (hδ : 0 < δ₀) {m₀ : ℕ} (hm : 1 ≤ m₀)
    {ε : ℝ} (hε_pos : 0 < ε) (hε_lt : ε < δ₀ / 2)
    {C_cap C_pos : ℝ} {B : ℕ} (pairing : ℝ → ℝ)
    (h_rallis : ∀ T : ℝ, 1 ≤ T →
      -C_cap * Real.exp (ε * T) ≤ pairing T ∧
      pairing T ≤ C_pos * (1 + T) ^ B - 2 * (m₀ : ℝ) * (I_ghost (T * δ₀)) ^ 2) :
    False := by
  have _ := hε_pos
  obtain ⟨c₀, hc₀_pos, hc₀⟩ := I_ghost_exp_lower
  have hm_real : (1 : ℝ) ≤ (m₀ : ℝ) := by exact_mod_cast hm
  have h_dom : ∀ᶠ T in atTop,
      2 * c₀ ^ 2 ≤
        C_cap * Real.exp ((ε - δ₀ / 2) * T) +
        C_pos * ((1 + T) ^ B * Real.exp (-(δ₀ / 2) * T)) := by
    filter_upwards [eventually_ge_atTop (max 1 (4 / δ₀))] with T hT
    have hT1 : 1 ≤ T := (le_max_left 1 (4 / δ₀)).trans hT
    have hT4 : 4 / δ₀ ≤ T := (le_max_right 1 (4 / δ₀)).trans hT
    have hTδ : 4 ≤ T * δ₀ := by
      have hmul := mul_le_mul_of_nonneg_right hT4 hδ.le
      rwa [div_mul_cancel₀ 4 hδ.ne'] at hmul
    have hI := hc₀ (T * δ₀) hTδ
    have hI_sq : c₀ ^ 2 * Real.exp (T * δ₀ / 2) ≤ (I_ghost (T * δ₀)) ^ 2 := by
      have hsq := mul_self_le_mul_self (by positivity) hI
      have hexp_sq : Real.exp (T * δ₀ / 4) * Real.exp (T * δ₀ / 4) = Real.exp (T * δ₀ / 2) := by
        rw [← Real.exp_add]
        ring_nf
      calc
        c₀ ^ 2 * Real.exp (T * δ₀ / 2)
            = (c₀ * Real.exp (T * δ₀ / 4)) * (c₀ * Real.exp (T * δ₀ / 4)) := by
              rw [← hexp_sq]; ring
        _ ≤ I_ghost (T * δ₀) * I_ghost (T * δ₀) := hsq
        _ = (I_ghost (T * δ₀)) ^ 2 := (sq _).symm
    have ⟨h_lo, h_hi⟩ := h_rallis T hT1
    have h_comb : 2 * (m₀ : ℝ) * (I_ghost (T * δ₀)) ^ 2 ≤
        C_cap * Real.exp (ε * T) + C_pos * (1 + T) ^ B := by
      linarith
    have h_m_ineq : 2 * c₀ ^ 2 * Real.exp (T * δ₀ / 2) ≤
        2 * (m₀ : ℝ) * (I_ghost (T * δ₀)) ^ 2 := by
      have h1 : 2 * c₀ ^ 2 * Real.exp (T * δ₀ / 2) ≤ 2 * (I_ghost (T * δ₀)) ^ 2 := by linarith
      have h2 : 2 * (I_ghost (T * δ₀)) ^ 2 ≤ 2 * (m₀ : ℝ) * (I_ghost (T * δ₀)) ^ 2 := by
        nlinarith [sq_nonneg (I_ghost (T * δ₀))]
      linarith
    have h_bound : 2 * c₀ ^ 2 * Real.exp (T * δ₀ / 2) ≤
        C_cap * Real.exp (ε * T) + C_pos * (1 + T) ^ B := h_m_ineq.trans h_comb
    have hexp_pos : 0 < Real.exp (T * δ₀ / 2) := Real.exp_pos _
    have hdiv := div_le_div_of_nonneg_right h_bound hexp_pos.le
    rw [mul_div_cancel_right₀ _ hexp_pos.ne', add_div] at hdiv
    have hterm1 : C_cap * Real.exp (ε * T) / Real.exp (T * δ₀ / 2) =
        C_cap * Real.exp ((ε - δ₀ / 2) * T) := by
      rw [mul_div_assoc, ← Real.exp_sub]
      ring_nf
    have hterm2 : C_pos * (1 + T) ^ B / Real.exp (T * δ₀ / 2) =
        C_pos * ((1 + T) ^ B * Real.exp (-(δ₀ / 2) * T)) := by
      rw [mul_div_assoc, div_eq_mul_inv, ← Real.exp_neg]
      ring_nf
    rwa [hterm1, hterm2] at hdiv
  have ht1 : Tendsto (fun T : ℝ => C_cap * Real.exp ((ε - δ₀ / 2) * T)) atTop (nhds 0) := by
    have hneg : ε - δ₀ / 2 < 0 := sub_neg.mpr hε_lt
    have hlin : Tendsto (fun T : ℝ => (ε - δ₀ / 2) * T) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg hneg tendsto_id
    simpa using tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp hlin)
  have ht2 : Tendsto (fun T : ℝ => C_pos * ((1 + T) ^ B * Real.exp (-(δ₀ / 2) * T)))
      atTop (nhds 0) := by
    have hhalf_pos : 0 < δ₀ / 2 := half_pos hδ
    have hlin : Tendsto (fun T : ℝ => (δ₀ / 2) * (1 + T)) atTop atTop :=
      (tendsto_atTop_add_const_left atTop 1 tendsto_id).const_mul_atTop hhalf_pos
    have hbase := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero B).comp hlin
    have hscale : (fun T : ℝ => (1 + T) ^ B * Real.exp (-(δ₀ / 2) * T)) =
        fun T => ((δ₀ / 2) ^ B * Real.exp (-(δ₀ / 2)))⁻¹ *
          (((δ₀ / 2) * (1 + T)) ^ B * Real.exp (-((δ₀ / 2) * (1 + T)))) := by
      ext T
      rw [mul_pow]
      have hfactor : Real.exp (-((δ₀ / 2) * (1 + T))) =
          Real.exp (-(δ₀ / 2)) * Real.exp (-(δ₀ / 2) * T) := by
        rw [← Real.exp_add]
        ring_nf
      rw [hfactor]
      have hnz : (δ₀ / 2) ^ B * Real.exp (-(δ₀ / 2)) ≠ 0 :=
        mul_ne_zero (pow_ne_zero B hhalf_pos.ne') (Real.exp_ne_zero _)
      field_simp [hnz]
    have hcore : Tendsto (fun T : ℝ => (1 + T) ^ B * Real.exp (-(δ₀ / 2) * T))
        atTop (nhds 0) := by
      rw [hscale]
      simpa using tendsto_const_nhds.mul hbase
    simpa using tendsto_const_nhds.mul hcore
  have hsum : Tendsto (fun T : ℝ =>
      C_cap * Real.exp ((ε - δ₀ / 2) * T) +
      C_pos * ((1 + T) ^ B * Real.exp (-(δ₀ / 2) * T))) atTop (nhds 0) := by
    simpa using ht1.add ht2
  have hlt := hsum.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < 2 * c₀ ^ 2))
  obtain ⟨T, hT1, hT2⟩ := (h_dom.and hlt).exists
  linarith

/-- Corollary (Critical Line `re(s) = 1/2`): if any putative off-line zero `s` admits a
Rallis-Theta temperedness witness at `δ₀ = |(spectralZ s).im|`, then `s.re = 1 / 2`. -/
theorem causal_critical_line_of_rallis_theta_cap
    (s : ℂ)
    (h_elim : ∀ δ₀ : ℝ, 0 < δ₀ → δ₀ = |(spectralZ s).im| →
      ∃ (m₀ : ℕ) (ε C_cap C_pos : ℝ) (B : ℕ) (pairing : ℝ → ℝ),
        1 ≤ m₀ ∧ 0 < ε ∧ ε < δ₀ / 2 ∧
        ∀ T : ℝ, 1 ≤ T →
          -C_cap * Real.exp (ε * T) ≤ pairing T ∧
          pairing T ≤ C_pos * (1 + T) ^ B - 2 * (m₀ : ℝ) * (I_ghost (T * δ₀)) ^ 2) :
    s.re = 1 / 2 := by
  rw [← spectralZ_im_eq_zero_iff]
  by_contra him
  have hδ : 0 < |(spectralZ s).im| := abs_pos.mpr him
  obtain ⟨m₀, ε, C_cap, C_pos, B, pairing, hm, hε_pos, hε_lt, hrallis⟩ :=
    h_elim |(spectralZ s).im| hδ rfl
  exact causal_rallis_theta_ghost_elimination hδ hm hε_pos hε_lt pairing hrallis

/-! ## 5. Companion `L²((0, ∞))` Lax-Phillips Defect Characterization -/

/-- Lax-Phillips off-line defect mode `η_{ρ₀}(x) = exp(-(δ₀ - i γ₀) x)` on `(0, ∞)`. -/
def lpDefectMode (δ₀ γ₀ x : ℝ) : ℂ :=
  Complex.exp (-((δ₀ : ℂ) - Complex.I * γ₀) * x)

theorem lpDefectMode_l2_normSq (δ₀ : ℝ) (hδ : 0 < δ₀) (γ₀ : ℝ) :
    ∫ x in Set.Ioi (0 : ℝ), ‖lpDefectMode δ₀ γ₀ x‖ ^ 2 = 1 / (2 * δ₀) := by
  have h_integrand : (fun x : ℝ => ‖lpDefectMode δ₀ γ₀ x‖ ^ 2) =
      fun x : ℝ => Real.exp (-(2 * δ₀) * x) := by
    ext x
    have hre : (-((δ₀ : ℂ) - Complex.I * γ₀) * x).re = -δ₀ * x := by
      simp only [neg_mul, Complex.neg_re, Complex.mul_re, Complex.sub_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.sub_im]
      ring
    rw [lpDefectMode, Complex.norm_exp, hre, ← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [h_integrand, integral_exp_mul_Ioi (a := -(2 * δ₀)) (by linarith) 0]
  simp only [mul_zero, Real.exp_zero]
  field_simp [hδ.ne']

theorem lpDefectMode_shift (δ₀ γ₀ x t : ℝ) :
    lpDefectMode δ₀ γ₀ (x + t) =
      Complex.exp (Complex.I * ((γ₀ : ℂ) + Complex.I * δ₀) * t) * lpDefectMode δ₀ γ₀ x := by
  simp only [lpDefectMode, ← Complex.exp_add]
  congr 1
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

theorem lpDefectMode_eigen_deriv (δ₀ γ₀ x : ℝ) :
    -Complex.I * deriv (lpDefectMode δ₀ γ₀) x =
      ((γ₀ : ℂ) + Complex.I * δ₀) * lpDefectMode δ₀ γ₀ x := by
  have hlin : HasDerivAt (fun y : ℝ => -((δ₀ : ℂ) - Complex.I * γ₀) * y)
      (-((δ₀ : ℂ) - Complex.I * γ₀) * 1) x := by
    simpa [Function.comp_def] using
      ((hasDerivAt_id x).ofReal_comp).const_mul (-((δ₀ : ℂ) - Complex.I * γ₀))
  have hexp : HasDerivAt (lpDefectMode δ₀ γ₀)
      (lpDefectMode δ₀ γ₀ x * (-((δ₀ : ℂ) - Complex.I * γ₀) * 1)) x :=
    hlin.cexp
  rw [hexp.deriv]
  calc
    -Complex.I * (lpDefectMode δ₀ γ₀ x * (-((δ₀ : ℂ) - Complex.I * γ₀) * 1))
        = (Complex.I * ((δ₀ : ℂ) - Complex.I * γ₀)) * lpDefectMode δ₀ γ₀ x := by ring
    _ = ((γ₀ : ℂ) + Complex.I * δ₀) * lpDefectMode δ₀ γ₀ x := by
        ring_nf
        rw [Complex.I_sq]
        ring

theorem mellin_tail_eval (n : ℕ) (hn : 1 ≤ n) {ρ : ℂ} (hρ : 0 < ρ.re) :
    ∫ y in Set.Ioi (Real.log n), Complex.exp (-ρ * y) = (n : ℂ) ^ (-ρ) / ρ := by
  have h_neg : (-ρ).re < 0 := by
    simpa only [Complex.neg_re, neg_lt_zero] using hρ
  rw [integral_exp_mul_complex_Ioi h_neg (Real.log n)]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hn
  have hn_ne : (n : ℂ) ≠ 0 := by exact_mod_cast hn_pos.ne'
  have hcpow : Complex.exp (-ρ * (Real.log n : ℂ)) = (n : ℂ) ^ (-ρ) := by
    rw [Complex.cpow_def_of_ne_zero hn_ne, ← Complex.ofReal_natCast,
      ← Complex.ofReal_log hn_pos.le, mul_comm]
  rw [hcpow]
  have hρ_ne : ρ ≠ 0 := by
    intro h0
    rw [h0, Complex.zero_re] at hρ
    exact lt_irrefl 0 hρ
  field_simp [hρ_ne]

/-- Coprime Euler factors `1 - 2^{1-ρ}` and `1 - 3^{1-ρ}` cannot simultaneously vanish
for any `ρ ≠ 1` in `re(ρ) > 1/2`. -/
theorem coprime_two_three_euler_factor_ne_zero {ρ : ℂ}
    (hre : 1 / 2 < ρ.re) (hne : ρ ≠ 1) :
    ¬ (1 - (2 : ℂ) ^ (1 - ρ) = 0 ∧ 1 - (3 : ℂ) ^ (1 - ρ) = 0) := by
  have _ := hre
  rintro ⟨h2, h3⟩
  have h2_eq : (2 : ℂ) ^ (1 - ρ) = 1 := (sub_eq_zero.mp h2).symm
  have h3_eq : (3 : ℂ) ^ (1 - ρ) = 1 := (sub_eq_zero.mp h3).symm
  have h2_exp : Complex.exp ((Real.log 2 : ℂ) * (1 - ρ)) = 1 := by
    have hlog2 : Complex.log (2 : ℂ) = (Real.log 2 : ℂ) := by simp
    rwa [← hlog2, ← Complex.cpow_def_of_ne_zero (by norm_num : (2 : ℂ) ≠ 0)]
  have h3_exp : Complex.exp ((Real.log 3 : ℂ) * (1 - ρ)) = 1 := by
    have hlog3 : Complex.log (3 : ℂ) = (Real.log 3 : ℂ) := by simp
    rwa [← hlog3, ← Complex.cpow_def_of_ne_zero (by norm_num : (3 : ℂ) ≠ 0)]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have h_re_one : ρ.re = 1 := by
    have hnorm : Real.exp (Real.log 2 * (1 - ρ.re)) = 1 := by
      have hre_val : ((Real.log 2 : ℂ) * (1 - ρ)).re = Real.log 2 * (1 - ρ.re) := by
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re,
          Complex.one_re, Complex.sub_im, Complex.one_im]
        ring
      have hnorm1 : ‖Complex.exp ((Real.log 2 : ℂ) * (1 - ρ))‖ = 1 := by
        rw [h2_exp, norm_one]
      rwa [Complex.norm_exp, hre_val] at hnorm1
    have hzero : Real.log 2 * (1 - ρ.re) = 0 :=
      Real.exp_injective (hnorm.trans Real.exp_zero.symm)
    have hsub : 1 - ρ.re = 0 := (mul_eq_zero.mp hzero).resolve_left hlog2_pos.ne'
    linarith
  have him_ne : ρ.im ≠ 0 := by
    intro him
    apply hne
    exact Complex.ext h_re_one him
  have h1sub : (1 - ρ) = -Complex.I * (ρ.im : ℂ) := by
    apply Complex.ext
    · simp [h_re_one]
    · simp
  rw [h1sub] at h2_exp h3_exp
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h2_exp
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp h3_exp
  have hk_im : -(Real.log 2 * ρ.im) = (k : ℝ) * (2 * Real.pi) := by
    have him := congrArg Complex.im hk
    simp only [Complex.mul_im, Complex.mul_re, Complex.neg_im, Complex.neg_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.intCast_re, Complex.intCast_im, Complex.re_ofNat, Complex.im_ofNat] at him
    linarith
  have hm_im : -(Real.log 3 * ρ.im) = (m : ℝ) * (2 * Real.pi) := by
    have him := congrArg Complex.im hm
    simp only [Complex.mul_im, Complex.mul_re, Complex.neg_im, Complex.neg_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.intCast_re, Complex.intCast_im, Complex.re_ofNat, Complex.im_ofNat] at him
    linarith
  have hk_ne : k ≠ 0 := by
    intro hk0
    rw [hk0, Int.cast_zero, zero_mul, neg_eq_zero] at hk_im
    exact (mul_ne_zero hlog2_pos.ne' him_ne) hk_im
  have hm_ne : m ≠ 0 := by
    intro hm0
    rw [hm0, Int.cast_zero, zero_mul, neg_eq_zero] at hm_im
    exact (mul_ne_zero hlog3_pos.ne' him_ne) hm_im
  have hcross : (m : ℝ) * Real.log 2 = (k : ℝ) * Real.log 3 := by
    have h1 : (m : ℝ) * (-(Real.log 2 * ρ.im)) = (k : ℝ) * (-(Real.log 3 * ρ.im)) := by
      calc
        (m : ℝ) * (-(Real.log 2 * ρ.im)) = (m : ℝ) * ((k : ℝ) * (2 * Real.pi)) := by rw [hk_im]
        _ = (k : ℝ) * ((m : ℝ) * (2 * Real.pi)) := by ring
        _ = (k : ℝ) * (-(Real.log 3 * ρ.im)) := by rw [hm_im]
    have h2' : ((m : ℝ) * Real.log 2) * (-ρ.im) = ((k : ℝ) * Real.log 3) * (-ρ.im) := by
      linarith
    exact mul_right_cancel₀ (neg_ne_zero.mpr him_ne) h2'
  have hnat_log : (m.natAbs : ℝ) * Real.log 2 = (k.natAbs : ℝ) * Real.log 3 := by
    rcases Int.lt_trichotomy k 0 with hk_neg | rfl | hk_pos
    · have hm_neg : m < 0 := by
        by_contra hm_nonneg
        have hm_ge : (0 : ℝ) ≤ (m : ℝ) := Int.cast_nonneg (le_of_not_gt hm_nonneg)
        have h_lhs : 0 ≤ (m : ℝ) * Real.log 2 := mul_nonneg hm_ge hlog2_pos.le
        have hk_lt : (k : ℝ) < 0 := Int.cast_lt_zero.mpr hk_neg
        have h_rhs : (k : ℝ) * Real.log 3 < 0 := mul_neg_of_neg_of_pos hk_lt hlog3_pos
        linarith
      have hma_int : (m.natAbs : ℤ) = -m := Int.ofNat_natAbs_of_nonpos hm_neg.le
      have hka_int : (k.natAbs : ℤ) = -k := Int.ofNat_natAbs_of_nonpos hk_neg.le
      have hma : (m.natAbs : ℝ) = -(m : ℝ) := by
        rw [← Int.cast_natCast m.natAbs, hma_int, Int.cast_neg]
      have hka : (k.natAbs : ℝ) = -(k : ℝ) := by
        rw [← Int.cast_natCast k.natAbs, hka_int, Int.cast_neg]
      rw [hma, hka]
      linarith
    · exact absurd rfl hk_ne
    · have hm_pos : 0 < m := by
        by_contra hm_nonpos
        have hm_le : (m : ℝ) ≤ 0 := Int.cast_nonpos.mpr (le_of_not_gt hm_nonpos)
        have h_lhs : (m : ℝ) * Real.log 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hm_le hlog2_pos.le
        have hk_gt : (0 : ℝ) < (k : ℝ) := Int.cast_pos.mpr hk_pos
        have h_rhs : 0 < (k : ℝ) * Real.log 3 := mul_pos hk_gt hlog3_pos
        linarith
      have hma_int : (m.natAbs : ℤ) = m := Int.natAbs_of_nonneg hm_pos.le
      have hka_int : (k.natAbs : ℤ) = k := Int.natAbs_of_nonneg hk_pos.le
      have hma : (m.natAbs : ℝ) = (m : ℝ) := by
        rw [← Int.cast_natCast m.natAbs, hma_int]
      have hka : (k.natAbs : ℝ) = (k : ℝ) := by
        rw [← Int.cast_natCast k.natAbs, hka_int]
      rw [hma, hka, hcross]
  have hpow_real : (2 : ℝ) ^ m.natAbs = (3 : ℝ) ^ k.natAbs := by
    have hexp := congrArg Real.exp hnat_log
    rwa [Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log (by norm_num),
      Real.exp_log (by norm_num)] at hexp
  have hpow_nat : (2 : ℕ) ^ m.natAbs = (3 : ℕ) ^ k.natAbs := by
    exact_mod_cast hpow_real
  have hm_abs_ne : m.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hm_ne
  have hdvd : 2 ∣ (3 : ℕ) ^ k.natAbs := by
    rw [← hpow_nat]
    exact dvd_pow_self 2 hm_abs_ne
  have hdvd3 : 2 ∣ 3 := Nat.Prime.dvd_of_dvd_pow Nat.prime_two hdvd
  norm_num at hdvd3

end HilbertPolyaAlpoge

end
