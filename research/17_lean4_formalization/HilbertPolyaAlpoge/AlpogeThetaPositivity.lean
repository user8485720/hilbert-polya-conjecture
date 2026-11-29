module

public import HilbertPolyaAlpoge.CoreDefs
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.LinearAlgebra.Matrix.Hermitian

@[expose] public section

/-!
# Alpöge Theta-Lift Chain, Bost–Arakelov Slope, & Positivity-Transfer Functor

Formalizes Sections 4 & 5 of the Hilbert–Pólya–Alpöge GRH formalization:
1. **Rallis–Petersson Gram Positivity & Chain Operator Slope** (Lemma 5.2 / `lem:m02-rallis-gram`):
   Self-adjointness, nonnegativity, strict positive-definiteness iff injectivity for
   `G := T.adjoint.comp T`, Cauchy–Schwarz Gram bound, and the Bost logarithmic norm
   bound along composable chains of Hilbert-space operators `Θ_k`.
2. **Bost–Arakelov Slope Inequality (Lemma M3) & Eisenstein `#Sha` Asymptotic Balance**
   (Lemma 4.4 & Theorem 4.5):
   `ArakelovBundle`, saturated lattice morphisms with torsion index `card_T`,
   `bost_arakelov_inj_form` and `bost_arakelov_quot_form`, and the asymptotic proof
   `eisenstein_sha_asymptotically_negligible` showing `#Sha` denominators never shift the
   critical exponent `1 / 2`.
3. **Exact Riesz-Bell Kernel `φ₄` Normalization & Log-Window Second Moment** (Equations 4.15–4.17):
   `phi4Bell` on `[-1, 1]`, `phi4Bell_integral_eq_one`, and `phi4Bell_second_moment = 69 / 44`.
4. **Landau Twisted Prime Weights, Riesz Multiplier Positivity, & Positivity-Transfer Functor**
   (Theorem 5.4 & Corollary 5.5):
   `landau_twisted_weight_nonneg`, `riesz_mellin_multiplier_pos`, `HilbPosSystem`, the
   Weil–Bochner sesquilinear form `weilForm`, translation invariance, conjugate-reflection
   intertwining, measure additivity, strict positivity transfer on infinite positive-mass
   spectra, and finite Weil–Bochner Gram matrix Hermiticity & positivity.
-/

noncomputable section

open Complex MeasureTheory
open scoped InnerProductSpace

namespace HilbertPolyaAlpoge

/-! ## 1. Rallis–Petersson Gram Positivity & Chain Operator Slope (Lemma 5.2) -/

section RallisPeterssonGram

/-- Rallis–Petersson Hermitian Gram operator `G := T† ∘L T` associated to a bounded
linear operator `T : H₀ →L[ℂ] H₁` between complex Hilbert spaces. -/
def rallisGram {H₀ H₁ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀]
    [CompleteSpace H₀] [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [CompleteSpace H₁] (T : H₀ →L[ℂ] H₁) : H₀ →L[ℂ] H₀ :=
  T.adjoint.comp T

theorem rallisGram_isSelfAdjoint {H₀ H₁ : Type*} [NormedAddCommGroup H₀]
    [InnerProductSpace ℂ H₀] [CompleteSpace H₀] [NormedAddCommGroup H₁]
    [InnerProductSpace ℂ H₁] [CompleteSpace H₁] (T : H₀ →L[ℂ] H₁) :
    IsSelfAdjoint (rallisGram T) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', rallisGram,
    ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]

theorem rallisGram_inner_eq {H₀ H₁ : Type*} [NormedAddCommGroup H₀]
    [InnerProductSpace ℂ H₀] [CompleteSpace H₀] [NormedAddCommGroup H₁]
    [InnerProductSpace ℂ H₁] [CompleteSpace H₁] (T : H₀ →L[ℂ] H₁) (f g : H₀) :
    ⟪rallisGram T f, g⟫_ℂ = ⟪T f, T g⟫_ℂ := by
  simp [rallisGram, ContinuousLinearMap.adjoint_inner_left]

theorem rallisGram_inner_self_eq_norm_sq {H₀ H₁ : Type*} [NormedAddCommGroup H₀]
    [InnerProductSpace ℂ H₀] [CompleteSpace H₀] [NormedAddCommGroup H₁]
    [InnerProductSpace ℂ H₁] [CompleteSpace H₁] (T : H₀ →L[ℂ] H₁) (f : H₀) :
    ⟪rallisGram T f, f⟫_ℂ = ((‖T f‖ ^ 2 : ℝ) : ℂ) := by
  rw [rallisGram_inner_eq, inner_self_eq_norm_sq_to_K]
  push_cast
  rfl

theorem rallisGram_inner_re_nonneg {H₀ H₁ : Type*} [NormedAddCommGroup H₀]
    [InnerProductSpace ℂ H₀] [CompleteSpace H₀] [NormedAddCommGroup H₁]
    [InnerProductSpace ℂ H₁] [CompleteSpace H₁] (T : H₀ →L[ℂ] H₁) (f : H₀) :
    0 ≤ (⟪rallisGram T f, f⟫_ℂ).re := by
  rw [rallisGram_inner_self_eq_norm_sq, Complex.ofReal_re]
  exact sq_nonneg _

theorem rallisGram_inner_im_zero {H₀ H₁ : Type*} [NormedAddCommGroup H₀]
    [InnerProductSpace ℂ H₀] [CompleteSpace H₀] [NormedAddCommGroup H₁]
    [InnerProductSpace ℂ H₁] [CompleteSpace H₁] (T : H₀ →L[ℂ] H₁) (f : H₀) :
    (⟪rallisGram T f, f⟫_ℂ).im = 0 := by
  rw [rallisGram_inner_self_eq_norm_sq, Complex.ofReal_im]

theorem rallisGram_strict_pos_iff_injective {H₀ H₁ : Type*} [NormedAddCommGroup H₀]
    [InnerProductSpace ℂ H₀] [CompleteSpace H₀] [NormedAddCommGroup H₁]
    [InnerProductSpace ℂ H₁] [CompleteSpace H₁] (T : H₀ →L[ℂ] H₁) :
    (∀ f : H₀, f ≠ 0 → 0 < (⟪rallisGram T f, f⟫_ℂ).re) ↔ Function.Injective T := by
  simp only [rallisGram_inner_self_eq_norm_sq, Complex.ofReal_re]
  constructor
  · intro h
    rw [injective_iff_map_eq_zero]
    intro f hf
    by_contra hf0
    have hpos := h f hf0
    rw [hf, norm_zero, sq, mul_zero] at hpos
    exact lt_irrefl 0 hpos
  · intro hInj f hf0
    have hTf : T f ≠ 0 := by
      intro h0
      exact hf0 (hInj (by simpa using h0))
    exact sq_pos_of_pos (norm_pos_iff.mpr hTf)

theorem rallisGram_cauchy_schwarz {H₀ H₁ : Type*} [NormedAddCommGroup H₀]
    [InnerProductSpace ℂ H₀] [CompleteSpace H₀] [NormedAddCommGroup H₁]
    [InnerProductSpace ℂ H₁] [CompleteSpace H₁] (T : H₀ →L[ℂ] H₁) (u : H₀) (w : H₁) :
    ‖⟪T u, w⟫_ℂ‖ ^ 2 ≤ (⟪rallisGram T u, u⟫_ℂ).re * ‖w‖ ^ 2 := by
  rw [rallisGram_inner_self_eq_norm_sq, Complex.ofReal_re]
  have hcs := norm_inner_le_norm (𝕜 := ℂ) (T u) w
  have hsq : ‖⟪T u, w⟫_ℂ‖ ^ 2 ≤ (‖T u‖ * ‖w‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hcs 2
  simpa [mul_pow] using hsq

/-- Recursive `m`-step composition `T_m = Θ_{m-1} ∘ ⋯ ∘ Θ_0 : H 0 →L[ℂ] H m` along a
sequence of Hilbert spaces `H : ℕ → Type*`. -/
def chainOp {H : ℕ → Type*} [∀ k, NormedAddCommGroup (H k)]
    [∀ k, InnerProductSpace ℂ (H k)] (Θ : ∀ k, H k →L[ℂ] H (k + 1)) :
    (m : ℕ) → (H 0 →L[ℂ] H m)
  | 0 => ContinuousLinearMap.id ℂ (H 0)
  | m + 1 => (Θ m).comp (chainOp Θ m)

theorem chainOp_norm_le_prod {H : ℕ → Type*} [∀ k, NormedAddCommGroup (H k)]
    [∀ k, InnerProductSpace ℂ (H k)] (Θ : ∀ k, H k →L[ℂ] H (k + 1)) (m : ℕ) :
    ‖chainOp Θ m‖ ≤ ∏ k ∈ Finset.range m, ‖Θ k‖ := by
  induction m with
  | zero =>
    simpa [chainOp] using ContinuousLinearMap.norm_id_le (𝕜 := ℂ) (E := H 0)
  | succ m ih =>
    rw [chainOp, Finset.prod_range_succ, mul_comm]
    exact (ContinuousLinearMap.opNorm_comp_le (Θ m) (chainOp Θ m)).trans
      (mul_le_mul_of_nonneg_left ih (norm_nonneg _))

theorem chainOp_log_norm_le_sum_log {H : ℕ → Type*} [∀ k, NormedAddCommGroup (H k)]
    [∀ k, InnerProductSpace ℂ (H k)] (Θ : ∀ k, H k →L[ℂ] H (k + 1)) (m : ℕ)
    (hT : 0 < ‖chainOp Θ m‖) (hΘ : ∀ k ∈ Finset.range m, 0 < ‖Θ k‖) :
    Real.log ‖chainOp Θ m‖ ≤ ∑ k ∈ Finset.range m, Real.log ‖Θ k‖ := by
  have hprod : 0 < ∏ k ∈ Finset.range m, ‖Θ k‖ :=
    Finset.prod_pos hΘ
  calc
    Real.log ‖chainOp Θ m‖ ≤ Real.log (∏ k ∈ Finset.range m, ‖Θ k‖) :=
      Real.log_le_log hT (chainOp_norm_le_prod Θ m)
    _ = ∑ k ∈ Finset.range m, Real.log ‖Θ k‖ :=
      Real.log_prod fun k hk => (hΘ k hk).ne'

/-- Per-step Bost analytic slope `(1 / (2m)) * log ‖G_m‖` of the `m`-step Rallis–Petersson
Gram operator `G_m = (chainOp Θ m)† ∘L (chainOp Θ m)`. -/
def bostChainSlope {H : ℕ → Type*} [∀ k, NormedAddCommGroup (H k)]
    [∀ k, InnerProductSpace ℂ (H k)] [∀ k, CompleteSpace (H k)]
    (Θ : ∀ k, H k →L[ℂ] H (k + 1)) (m : ℕ) : ℝ :=
  (1 / (2 * (m : ℝ))) * Real.log ‖rallisGram (chainOp Θ m)‖

theorem bostChainSlope_eq {H : ℕ → Type*} [∀ k, NormedAddCommGroup (H k)]
    [∀ k, InnerProductSpace ℂ (H k)] [∀ k, CompleteSpace (H k)]
    (Θ : ∀ k, H k →L[ℂ] H (k + 1)) {m : ℕ} (hm : 0 < m) :
    bostChainSlope Θ m = (1 / (m : ℝ)) * Real.log ‖chainOp Θ m‖ := by
  unfold bostChainSlope rallisGram
  rw [ContinuousLinearMap.norm_adjoint_comp_self, ← sq, Real.log_pow, Nat.cast_ofNat]
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  field_simp [hmR]

theorem bostChainSlope_le_uniform {H : ℕ → Type*} [∀ k, NormedAddCommGroup (H k)]
    [∀ k, InnerProductSpace ℂ (H k)] [∀ k, CompleteSpace (H k)]
    (Θ : ∀ k, H k →L[ℂ] H (k + 1)) {m : ℕ} (hm : 0 < m)
    (hT : 0 < ‖chainOp Θ m‖) (hΘ : ∀ k ∈ Finset.range m, 0 < ‖Θ k‖)
    {M : ℝ} (hM : ∀ k ∈ Finset.range m, Real.log ‖Θ k‖ ≤ M) :
    bostChainSlope Θ m ≤ M := by
  rw [bostChainSlope_eq Θ hm]
  have hsum : ∑ k ∈ Finset.range m, Real.log ‖Θ k‖ ≤ (m : ℝ) * M := by
    calc
      ∑ k ∈ Finset.range m, Real.log ‖Θ k‖ ≤ ∑ _k ∈ Finset.range m, M :=
        Finset.sum_le_sum hM
      _ = (m : ℝ) * M := by simp [nsmul_eq_mul]
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hlog := (chainOp_log_norm_le_sum_log Θ m hT hΘ).trans hsum
  calc
    (1 / (m : ℝ)) * Real.log ‖chainOp Θ m‖ ≤ (1 / (m : ℝ)) * ((m : ℝ) * M) :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = M := by field_simp [hm_pos.ne']

theorem chainOp_injective_of_steps {H : ℕ → Type*} [∀ k, NormedAddCommGroup (H k)]
    [∀ k, InnerProductSpace ℂ (H k)] (Θ : ∀ k, H k →L[ℂ] H (k + 1)) (m : ℕ)
    (hInj : ∀ k ∈ Finset.range m, Function.Injective (Θ k)) :
    Function.Injective (chainOp Θ m) := by
  induction m with
  | zero =>
    simpa [chainOp] using Function.injective_id
  | succ m ih =>
    rw [chainOp, ContinuousLinearMap.coe_comp]
    refine Function.Injective.comp (hInj m (Finset.mem_range.mpr (Nat.lt_succ_self m))) ?_
    exact ih fun k hk => hInj k (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hk)))

/-- Homogeneous list-fold composition `Θ_{m-1} ∘ ⋯ ∘ Θ_0` via `List.foldl`. -/
def listChainOp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Θs : List (H →L[ℂ] H)) : H →L[ℂ] H :=
  Θs.foldl (fun acc T => T.comp acc) (ContinuousLinearMap.id ℂ H)

private theorem listChainOp_foldl_norm_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (Θs : List (H →L[ℂ] H)) (init : H →L[ℂ] H) :
    ‖Θs.foldl (fun acc T => T.comp acc) init‖ ≤
      ‖init‖ * (Θs.map fun T => ‖T‖).prod := by
  induction Θs generalizing init with
  | nil => simp
  | cons T ts ih =>
    simp only [List.foldl_cons, List.map_cons, List.prod_cons]
    refine (ih (T.comp init)).trans ?_
    have hcomp : ‖T.comp init‖ ≤ ‖T‖ * ‖init‖ := ContinuousLinearMap.opNorm_comp_le T init
    calc
      ‖T.comp init‖ * (ts.map fun x => ‖x‖).prod ≤
          (‖T‖ * ‖init‖) * (ts.map fun x => ‖x‖).prod :=
        mul_le_mul_of_nonneg_right hcomp (List.prod_nonneg (by simp [norm_nonneg]))
      _ = ‖init‖ * (‖T‖ * (ts.map fun x => ‖x‖).prod) := by ring

theorem listChainOp_norm_le_prod {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Θs : List (H →L[ℂ] H)) :
    ‖listChainOp Θs‖ ≤ (Θs.map fun T => ‖T‖).prod := by
  have h := listChainOp_foldl_norm_le Θs (ContinuousLinearMap.id ℂ H)
  have hid : ‖ContinuousLinearMap.id ℂ H‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  exact h.trans (mul_le_of_le_one_left (List.prod_nonneg (by simp [norm_nonneg])) hid)

private theorem list_log_prod_norm {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (Θs : List (H →L[ℂ] H)) (hΘ : ∀ T ∈ Θs, 0 < ‖T‖) :
    Real.log (Θs.map fun T => ‖T‖).prod = (Θs.map fun T => Real.log ‖T‖).sum := by
  induction Θs with
  | nil => simp
  | cons T ts ih =>
    have hTpos : 0 < ‖T‖ := hΘ T (by simp)
    have hts_pos : ∀ U ∈ ts, 0 < ‖U‖ := fun U hU => hΘ U (by simp [hU])
    have hts_prod : (ts.map fun U => ‖U‖).prod ≠ 0 := by
      refine (List.prod_pos ?_).ne'
      intro x hx
      rcases List.mem_map.mp hx with ⟨U, hUmem, rfl⟩
      exact hts_pos U hUmem
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    rw [Real.log_mul hTpos.ne' hts_prod, ih hts_pos]

theorem listChainOp_log_norm_le_sum_log {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (Θs : List (H →L[ℂ] H))
    (hT : 0 < ‖listChainOp Θs‖) (hΘ : ∀ T ∈ Θs, 0 < ‖T‖) :
    Real.log ‖listChainOp Θs‖ ≤ (Θs.map fun T => Real.log ‖T‖).sum := by
  calc
    Real.log ‖listChainOp Θs‖ ≤ Real.log (Θs.map fun T => ‖T‖).prod :=
      Real.log_le_log hT (listChainOp_norm_le_prod Θs)
    _ = (Θs.map fun T => Real.log ‖T‖).sum := list_log_prod_norm Θs hΘ

end RallisPeterssonGram

/-! ## 2. Bost–Arakelov Slope Inequality (Lemma M3) & Eisenstein `#Sha` Balance -/

section BostArakelovSha

/-- Arakelov Hermitian vector bundle data over `Spec 𝒪_K`: positive rank `rk`,
Arakelov degree `deg`, and Harder–Narasimhan slope extrema `μ_min ≤ deg / rk ≤ μ_max`. -/
structure ArakelovBundle where
  rk : ℕ
  deg : ℝ
  μ_max : ℝ
  μ_min : ℝ
  rk_pos : 0 < rk
  hn_bounds : μ_min ≤ deg / (rk : ℝ) ∧ deg / (rk : ℝ) ≤ μ_max

/-- Arakelov slope `μ̂(E) := deĝ(E) / rk(E)`. -/
def ArakelovBundle.slope (E : ArakelovBundle) : ℝ := E.deg / (E.rk : ℝ)

theorem ArakelovBundle.rk_cast_pos (E : ArakelovBundle) : (0 : ℝ) < E.rk :=
  Nat.cast_pos.mpr E.rk_pos

theorem ArakelovBundle.mul_slope (E : ArakelovBundle) : (E.rk : ℝ) * E.slope = E.deg := by
  unfold ArakelovBundle.slope
  field_simp [E.rk_cast_pos.ne']

/-- Saturated injective morphism `φ : E ↪ F` over `Spec 𝒪_K` with `places` archimedean
embeddings `σ : K ↪ ℂ`, saturation subbundle `sat ⊂ F`, and finite torsion quotient
`T = sat / φ(E)` of cardinality `card_T ≥ 1`. -/
structure SaturatedLatticeMorphism (E F : ArakelovBundle) (places : ℕ) where
  sat : ArakelovBundle
  sat_rk_eq : sat.rk = E.rk
  rk_le : E.rk ≤ F.rk
  card_T : ℕ
  card_T_pos : 1 ≤ card_T
  wedgeOpNorm : Fin places → ℝ
  wedgeOpNorm_pos : ∀ σ, 0 < wedgeOpNorm σ
  arakelov_deg_lattice_index :
    E.deg + Real.log (card_T : ℝ) = sat.deg + ∑ σ : Fin places, Real.log (wedgeOpNorm σ)
  sat_slope_le_mu_max : sat.slope ≤ F.μ_max

/-- Lemma M3 (Injective form):
`deĝ(E) + log #T ≤ rk(E) · μ̂_max(F) + ∑_σ log ‖∧^r φ_σ‖_op`. -/
theorem bost_arakelov_inj_form {E F : ArakelovBundle} {places : ℕ}
    (φ : SaturatedLatticeMorphism E F places) :
    E.deg + Real.log (φ.card_T : ℝ) ≤
      (E.rk : ℝ) * F.μ_max + ∑ σ : Fin places, Real.log (φ.wedgeOpNorm σ) := by
  have hsat_deg : φ.sat.deg ≤ (E.rk : ℝ) * F.μ_max := by
    calc
      φ.sat.deg = (φ.sat.rk : ℝ) * φ.sat.slope := φ.sat.mul_slope.symm
      _ = (E.rk : ℝ) * φ.sat.slope := by rw [φ.sat_rk_eq]
      _ ≤ (E.rk : ℝ) * F.μ_max :=
        mul_le_mul_of_nonneg_left φ.sat_slope_le_mu_max E.rk_cast_pos.le
  rw [φ.arakelov_deg_lattice_index]
  linarith

/-- Generically surjective morphism `ψ : E → Q` onto `Q` of rank `q₀ = Q.rk ≥ 1` with
quotient-metric image `imgQuot = ψ(E)` and finite torsion cokernel `T_cok = Q / ψ(E)`. -/
structure QuotientLatticeMorphism (E Q : ArakelovBundle) (places : ℕ) where
  imgQuot : ArakelovBundle
  img_rk_eq : imgQuot.rk = Q.rk
  rk_le : Q.rk ≤ E.rk
  card_Tcok : ℕ
  card_Tcok_pos : 1 ≤ card_Tcok
  opNorm : Fin places → ℝ
  opNorm_pos : ∀ σ, 0 < opNorm σ
  wedgeOpNorm : Fin places → ℝ
  wedgeOpNorm_pos : ∀ σ, 0 < wedgeOpNorm σ
  wedgeOpNorm_le : ∀ σ, wedgeOpNorm σ ≤ (opNorm σ) ^ Q.rk
  img_deg_lattice_index :
    imgQuot.deg + Real.log (card_Tcok : ℝ) =
      Q.deg + ∑ σ : Fin places, Real.log (wedgeOpNorm σ)
  mu_min_le_img_slope : E.μ_min ≤ imgQuot.slope

/-- Extracting the saturated subbundle embedding `I_quot ↪ Q` (with saturation `Q`). -/
def QuotientLatticeMorphism.toSaturated {E Q : ArakelovBundle} {places : ℕ}
    (ψ : QuotientLatticeMorphism E Q places) :
    SaturatedLatticeMorphism ψ.imgQuot Q places where
  sat := Q
  sat_rk_eq := ψ.img_rk_eq.symm
  rk_le := le_of_eq ψ.img_rk_eq
  card_T := ψ.card_Tcok
  card_T_pos := ψ.card_Tcok_pos
  wedgeOpNorm := ψ.wedgeOpNorm
  wedgeOpNorm_pos := ψ.wedgeOpNorm_pos
  arakelov_deg_lattice_index := ψ.img_deg_lattice_index
  sat_slope_le_mu_max := Q.hn_bounds.2

/-- Lemma M3 (Quotient-induced form):
`μ̂_min(E) + (1 / rk(Q)) · log #T_cok ≤ μ̂(Q) + ∑_σ log ‖ψ_σ‖_op`. -/
theorem bost_arakelov_quot_form {E Q : ArakelovBundle} {places : ℕ}
    (ψ : QuotientLatticeMorphism E Q places) :
    E.μ_min + (1 / (Q.rk : ℝ)) * Real.log (ψ.card_Tcok : ℝ) ≤
      Q.slope + ∑ σ : Fin places, Real.log (ψ.opNorm σ) := by
  have hq0_pos : (0 : ℝ) < Q.rk := Q.rk_cast_pos
  have h_img_deg : (Q.rk : ℝ) * E.μ_min ≤ ψ.imgQuot.deg := by
    calc
      (Q.rk : ℝ) * E.μ_min ≤ (Q.rk : ℝ) * ψ.imgQuot.slope :=
        mul_le_mul_of_nonneg_left ψ.mu_min_le_img_slope hq0_pos.le
      _ = (ψ.imgQuot.rk : ℝ) * ψ.imgQuot.slope := by rw [ψ.img_rk_eq]
      _ = ψ.imgQuot.deg := ψ.imgQuot.mul_slope
  have h_wedge :
      ∑ σ : Fin places, Real.log (ψ.wedgeOpNorm σ) ≤
        (Q.rk : ℝ) * ∑ σ : Fin places, Real.log (ψ.opNorm σ) := by
    calc
      ∑ σ : Fin places, Real.log (ψ.wedgeOpNorm σ) ≤
          ∑ σ : Fin places, Real.log ((ψ.opNorm σ) ^ Q.rk) := by
        refine Finset.sum_le_sum fun σ _ => ?_
        exact Real.log_le_log (ψ.wedgeOpNorm_pos σ) (ψ.wedgeOpNorm_le σ)
      _ = ∑ σ : Fin places, (Q.rk : ℝ) * Real.log (ψ.opNorm σ) := by
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [Real.log_pow]
      _ = (Q.rk : ℝ) * ∑ σ : Fin places, Real.log (ψ.opNorm σ) := by
        rw [← Finset.mul_sum]
  have h_num :
      (Q.rk : ℝ) * E.μ_min + Real.log (ψ.card_Tcok : ℝ) ≤
        (Q.rk : ℝ) * (Q.slope + ∑ σ : Fin places, Real.log (ψ.opNorm σ)) := by
    calc
      (Q.rk : ℝ) * E.μ_min + Real.log (ψ.card_Tcok : ℝ)
          ≤ ψ.imgQuot.deg + Real.log (ψ.card_Tcok : ℝ) := by linarith
      _ = Q.deg + ∑ σ : Fin places, Real.log (ψ.wedgeOpNorm σ) := ψ.img_deg_lattice_index
      _ ≤ Q.deg + (Q.rk : ℝ) * ∑ σ : Fin places, Real.log (ψ.opNorm σ) := by linarith
      _ = (Q.rk : ℝ) * Q.slope + (Q.rk : ℝ) * ∑ σ : Fin places, Real.log (ψ.opNorm σ) := by
        rw [Q.mul_slope]
      _ = (Q.rk : ℝ) * (Q.slope + ∑ σ : Fin places, Real.log (ψ.opNorm σ)) := by ring
  calc
    E.μ_min + (1 / (Q.rk : ℝ)) * Real.log (ψ.card_Tcok : ℝ)
        = ((Q.rk : ℝ) * E.μ_min + Real.log (ψ.card_Tcok : ℝ)) / (Q.rk : ℝ) := by
      field_simp [hq0_pos.ne']
    _ ≤ ((Q.rk : ℝ) * (Q.slope + ∑ σ : Fin places, Real.log (ψ.opNorm σ))) / (Q.rk : ℝ) :=
      div_le_div_of_nonneg_right h_num hq0_pos.le
    _ = Q.slope + ∑ σ : Fin places, Real.log (ψ.opNorm σ) := by
      field_simp [hq0_pos.ne']

/-- Non-vacuity witness for `ArakelovBundle`, `SaturatedLatticeMorphism`, and
`QuotientLatticeMorphism` (rank `2` bundle with torsion index `5`). -/
theorem bost_arakelov_nonvacuous_witness :
    ∃ (E F : ArakelovBundle) (φ : SaturatedLatticeMorphism E F 1),
      E.deg + Real.log (φ.card_T : ℝ) <
        (E.rk : ℝ) * F.μ_max + ∑ σ : Fin 1, Real.log (φ.wedgeOpNorm σ) := by
  let E : ArakelovBundle :=
    { rk := 2, deg := 0, μ_max := 0, μ_min := 0, rk_pos := by norm_num,
      hn_bounds := by norm_num }
  let F : ArakelovBundle :=
    { rk := 3, deg := 6, μ_max := 3, μ_min := 1, rk_pos := by norm_num,
      hn_bounds := by norm_num }
  let satB : ArakelovBundle :=
    { rk := 2, deg := Real.log 5, μ_max := Real.log 5 / 2, μ_min := Real.log 5 / 2,
      rk_pos := by norm_num, hn_bounds := by norm_num }
  have hlog5_le_four : Real.log 5 ≤ 4 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5)
    linarith
  have hlog5_le : satB.slope ≤ F.μ_max := by
    change Real.log 5 / 2 ≤ 3
    linarith
  let φ : SaturatedLatticeMorphism E F 1 :=
    { sat := satB
      sat_rk_eq := rfl
      rk_le := by norm_num
      card_T := 5
      card_T_pos := by norm_num
      wedgeOpNorm := fun _ => 1
      wedgeOpNorm_pos := fun _ => by norm_num
      arakelov_deg_lattice_index := by simp [E, satB]
      sat_slope_le_mu_max := hlog5_le }
  refine ⟨E, F, φ, ?_⟩
  have hlog5 : Real.log 5 < (2 : ℝ) * 3 := by linarith
  simpa [E, F, φ] using hlog5

theorem bost_arakelov_quot_nonvacuous_witness :
    ∃ (E Q : ArakelovBundle) (ψ : QuotientLatticeMorphism E Q 1),
      E.μ_min + (1 / (Q.rk : ℝ)) * Real.log (ψ.card_Tcok : ℝ) <
        Q.slope + ∑ σ : Fin 1, Real.log (ψ.opNorm σ) := by
  let E : ArakelovBundle :=
    { rk := 3, deg := 0, μ_max := 0, μ_min := -1, rk_pos := by norm_num,
      hn_bounds := by norm_num }
  let Q : ArakelovBundle :=
    { rk := 2, deg := 6, μ_max := 4, μ_min := 2, rk_pos := by norm_num,
      hn_bounds := by norm_num }
  let I : ArakelovBundle :=
    { rk := 2, deg := 6 - Real.log 5, μ_max := 3 - Real.log 5 / 2, μ_min := 3 - Real.log 5 / 2,
      rk_pos := by norm_num, hn_bounds := by constructor <;> linarith }
  have hlog5_le_four : Real.log 5 ≤ 4 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5)
    linarith
  have hmu_le : E.μ_min ≤ I.slope := by
    change (-1 : ℝ) ≤ (6 - Real.log 5) / 2
    linarith
  let ψ : QuotientLatticeMorphism E Q 1 :=
    { imgQuot := I
      img_rk_eq := rfl
      rk_le := by norm_num
      card_Tcok := 5
      card_Tcok_pos := by norm_num
      opNorm := fun _ => 1
      opNorm_pos := fun _ => by norm_num
      wedgeOpNorm := fun _ => 1
      wedgeOpNorm_pos := fun _ => by norm_num
      wedgeOpNorm_le := fun _ => by norm_num
      img_deg_lattice_index := by simp [I, Q]
      mu_min_le_img_slope := hmu_le }
  refine ⟨E, Q, ψ, ?_⟩
  simp only [E, Q, ψ, ArakelovBundle.slope, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    one_smul, Real.log_one, add_zero]
  norm_num
  linarith

theorem eisenstein_sha_log_bound {C_sha κ : ℝ} (hC : 0 < C_sha) {sha : ℝ → ℝ}
    (hsha : ∀ X : ℝ, 2 ≤ X → 1 ≤ sha X ∧ sha X ≤ C_sha * X ^ κ)
    {X : ℝ} (hX : 2 ≤ X) :
    0 ≤ Real.log (sha X) ∧ Real.log (sha X) ≤ Real.log C_sha + κ * Real.log X := by
  obtain ⟨h1, h2⟩ := hsha X hX
  have hXpos : 0 < X := by linarith
  have hsha_pos : 0 < sha X := lt_of_lt_of_le zero_lt_one h1
  have hrpow_pos : 0 < X ^ κ := Real.rpow_pos_of_pos hXpos κ
  refine ⟨Real.log_nonneg h1, ?_⟩
  calc
    Real.log (sha X) ≤ Real.log (C_sha * X ^ κ) := Real.log_le_log hsha_pos h2
    _ = Real.log C_sha + Real.log (X ^ κ) := Real.log_mul hC.ne' hrpow_pos.ne'
    _ = Real.log C_sha + κ * Real.log X := by rw [Real.log_rpow hXpos]

/-- Theorem 4.5 (Eisenstein `#Sha` Asymptotic Balance):
Any polynomial congruence denominator bound `1 ≤ #Sha(X) ≤ C_sha * X ^ κ` contributes
`log(#Sha(X)) / (sqrt X * log X) → 0` as `X → ∞`, preserving the exact `1 / 2` critical
exponent in Inequality `(M)`. -/
theorem eisenstein_sha_asymptotically_negligible {C_sha κ : ℝ} (hC : 0 < C_sha)
    {sha : ℝ → ℝ} (hsha : ∀ X : ℝ, 2 ≤ X → 1 ≤ sha X ∧ sha X ≤ C_sha * X ^ κ) :
    Filter.Tendsto (fun X : ℝ => Real.log (sha X) / (Real.sqrt X * Real.log X))
      Filter.atTop (nhds 0) := by
  have hsqrt : Filter.Tendsto Real.sqrt Filter.atTop Filter.atTop := Real.tendsto_sqrt_atTop
  have hlog : Filter.Tendsto Real.log Filter.atTop Filter.atTop := Real.tendsto_log_atTop
  have hprod : Filter.Tendsto (fun X : ℝ => Real.sqrt X * Real.log X) Filter.atTop Filter.atTop :=
    hsqrt.atTop_mul_atTop₀ hlog
  have hterm1 :
      Filter.Tendsto (fun X : ℝ => Real.log C_sha / (Real.sqrt X * Real.log X))
        Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hprod
  have hterm2 :
      Filter.Tendsto (fun X : ℝ => κ / Real.sqrt X) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hsqrt
  have hupper :
      Filter.Tendsto (fun X : ℝ => Real.log C_sha / (Real.sqrt X * Real.log X) + κ / Real.sqrt X)
        Filter.atTop (nhds 0) := by
    simpa using hterm1.add hterm2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · refine Filter.eventually_atTop.mpr ⟨2, fun X hX => ?_⟩
    have hlog_nn := (eisenstein_sha_log_bound hC hsha hX).1
    have hsqrt_nn : 0 ≤ Real.sqrt X := Real.sqrt_nonneg X
    have hlogX_nn : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
    exact div_nonneg hlog_nn (mul_nonneg hsqrt_nn hlogX_nn)
  · refine Filter.eventually_atTop.mpr ⟨2, fun X hX => ?_⟩
    have hbound := (eisenstein_sha_log_bound hC hsha hX).2
    have hsqrt_pos : 0 < Real.sqrt X := Real.sqrt_pos.mpr (by linarith)
    have hlogX_pos : 0 < Real.log X := Real.log_pos (by linarith)
    have hden_pos : 0 < Real.sqrt X * Real.log X := mul_pos hsqrt_pos hlogX_pos
    calc
      Real.log (sha X) / (Real.sqrt X * Real.log X)
          ≤ (Real.log C_sha + κ * Real.log X) / (Real.sqrt X * Real.log X) :=
        div_le_div_of_nonneg_right hbound hden_pos.le
      _ = Real.log C_sha / (Real.sqrt X * Real.log X) + κ / Real.sqrt X := by
        field_simp [hsqrt_pos.ne', hlogX_pos.ne']

/-- Per-step Bost–Arakelov `#Sha` penalty suppression: along a chain of length
`m X ≥ c_m * sqrt X` (`c_m > 0`), the normalized `#Sha` penalty
`log(#Sha(X)) / (m X * log X)` also tends to `0`. -/
theorem bost_eisenstein_sha_balance {C_sha κ c_m : ℝ} (hC : 0 < C_sha) (hc : 0 < c_m)
    {sha m : ℝ → ℝ} (hsha : ∀ X : ℝ, 2 ≤ X → 1 ≤ sha X ∧ sha X ≤ C_sha * X ^ κ)
    (hm : ∀ X : ℝ, 2 ≤ X → c_m * Real.sqrt X ≤ m X) :
    Filter.Tendsto (fun X : ℝ => Real.log (sha X) / (m X * Real.log X))
      Filter.atTop (nhds 0) := by
  have hbase := (eisenstein_sha_asymptotically_negligible hC hsha).const_mul (1 / c_m)
  simp only [mul_zero] at hbase
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbase ?_ ?_
  · refine Filter.eventually_atTop.mpr ⟨2, fun X hX => ?_⟩
    have hlog_nn := (eisenstein_sha_log_bound hC hsha hX).1
    have hsqrt_pos : 0 < Real.sqrt X := Real.sqrt_pos.mpr (by linarith)
    have hm_nn : 0 ≤ m X := le_trans (mul_nonneg hc.le hsqrt_pos.le) (hm X hX)
    have hlogX_nn : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
    exact div_nonneg hlog_nn (mul_nonneg hm_nn hlogX_nn)
  · refine Filter.eventually_atTop.mpr ⟨2, fun X hX => ?_⟩
    have hlog_nn := (eisenstein_sha_log_bound hC hsha hX).1
    have hsqrt_pos : 0 < Real.sqrt X := Real.sqrt_pos.mpr (by linarith)
    have hlogX_pos : 0 < Real.log X := Real.log_pos (by linarith)
    have hden1 : 0 < (c_m * Real.sqrt X) * Real.log X :=
      mul_pos (mul_pos hc hsqrt_pos) hlogX_pos
    have hden_le : (c_m * Real.sqrt X) * Real.log X ≤ m X * Real.log X :=
      mul_le_mul_of_nonneg_right (hm X hX) hlogX_pos.le
    calc
      Real.log (sha X) / (m X * Real.log X)
          ≤ Real.log (sha X) / ((c_m * Real.sqrt X) * Real.log X) :=
        div_le_div_of_nonneg_left hlog_nn hden1 hden_le
      _ = (1 / c_m) * (Real.log (sha X) / (Real.sqrt X * Real.log X)) := by
        field_simp [hc.ne', hsqrt_pos.ne', hlogX_pos.ne']

end BostArakelovSha

/-! ## 3. Exact Riesz-Bell Kernel `φ₄` Normalization & Second Moment (Eqs. 4.15–4.17) -/

section RieszBellKernel

/-- Smooth compactly supported Riesz-bell kernel `φ₄(v) := (315 / 256) * (1 - v²)⁴`. -/
def phi4Bell (v : ℝ) : ℝ := (315 / 256 : ℝ) * (1 - v ^ 2) ^ 4

theorem phi4Bell_nonneg {v : ℝ} (_hv : v ∈ Set.Icc (-1 : ℝ) 1) : 0 ≤ phi4Bell v := by
  unfold phi4Bell
  positivity

theorem phi4Bell_even (v : ℝ) : phi4Bell (-v) = phi4Bell v := by
  simp [phi4Bell]

private def phi4Antideriv (v : ℝ) : ℝ :=
  (315 / 256 : ℝ) *
    (v - (4 / 3 : ℝ) * v ^ 3 + (6 / 5 : ℝ) * v ^ 5 - (4 / 7 : ℝ) * v ^ 7 + (1 / 9 : ℝ) * v ^ 9)

private theorem hasDerivAt_const_mul_pow_succ (c : ℝ) (n : ℕ) (v : ℝ) :
    HasDerivAt (fun x : ℝ => c * x ^ (n + 1)) (c * ((n + 1 : ℕ) : ℝ) * v ^ n) v := by
  simpa [mul_assoc] using HasDerivAt.const_mul c (hasDerivAt_pow (n + 1) v)

private theorem hasDerivAt_phi4Antideriv (v : ℝ) :
    HasDerivAt phi4Antideriv (phi4Bell v) v := by
  unfold phi4Antideriv phi4Bell
  have h1 : HasDerivAt id 1 v := hasDerivAt_id v
  have h3 := hasDerivAt_const_mul_pow_succ (4 / 3 : ℝ) 2 v
  have h5 := hasDerivAt_const_mul_pow_succ (6 / 5 : ℝ) 4 v
  have h7 := hasDerivAt_const_mul_pow_succ (4 / 7 : ℝ) 6 v
  have h9 := hasDerivAt_const_mul_pow_succ (1 / 9 : ℝ) 8 v
  have hsum := (((h1.sub h3).add h5).sub h7).add h9
  have hmul := HasDerivAt.const_mul (315 / 256 : ℝ) hsum
  convert hmul using 1
  · ext x; simp
  · norm_num; ring

theorem phi4Bell_integral_eq_one : ∫ v in (-1 : ℝ)..1, phi4Bell v = 1 := by
  have hcont : Continuous phi4Bell := by
    unfold phi4Bell
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun v _ => hasDerivAt_phi4Antideriv v) (hcont.intervalIntegrable (-1) 1)]
  unfold phi4Antideriv
  norm_num

private def phi4MomentAntideriv (v : ℝ) : ℝ :=
  (315 / 256 : ℝ) *
    ((25 / 16 : ℝ) *
        (v - (4 / 3 : ℝ) * v ^ 3 + (6 / 5 : ℝ) * v ^ 5 - (4 / 7 : ℝ) * v ^ 7 +
          (1 / 9 : ℝ) * v ^ 9) +
      (5 / 8 : ℝ) *
        ((1 / 2 : ℝ) * v ^ 2 - v ^ 4 + v ^ 6 - (1 / 2 : ℝ) * v ^ 8 + (1 / 10 : ℝ) * v ^ 10) +
      (1 / 16 : ℝ) *
        ((1 / 3 : ℝ) * v ^ 3 - (4 / 5 : ℝ) * v ^ 5 + (6 / 7 : ℝ) * v ^ 7 -
          (4 / 9 : ℝ) * v ^ 9 + (1 / 11 : ℝ) * v ^ 11))

private theorem hasDerivAt_phi4MomentAntideriv (v : ℝ) :
    HasDerivAt phi4MomentAntideriv (phi4Bell v * (5 / 4 + v / 4) ^ 2) v := by
  unfold phi4MomentAntideriv phi4Bell
  have h1 : HasDerivAt id 1 v := hasDerivAt_id v
  have hp0 := HasDerivAt.const_mul (25 / 16 : ℝ)
    ((((h1.sub (hasDerivAt_const_mul_pow_succ (4 / 3 : ℝ) 2 v)).add
      (hasDerivAt_const_mul_pow_succ (6 / 5 : ℝ) 4 v)).sub
      (hasDerivAt_const_mul_pow_succ (4 / 7 : ℝ) 6 v)).add
      (hasDerivAt_const_mul_pow_succ (1 / 9 : ℝ) 8 v))
  have hp1 := HasDerivAt.const_mul (5 / 8 : ℝ)
    (((((hasDerivAt_const_mul_pow_succ (1 / 2 : ℝ) 1 v).sub (hasDerivAt_pow 4 v)).add
      (hasDerivAt_pow 6 v)).sub
      (hasDerivAt_const_mul_pow_succ (1 / 2 : ℝ) 7 v)).add
      (hasDerivAt_const_mul_pow_succ (1 / 10 : ℝ) 9 v))
  have hp2 := HasDerivAt.const_mul (1 / 16 : ℝ)
    (((((hasDerivAt_const_mul_pow_succ (1 / 3 : ℝ) 2 v).sub
      (hasDerivAt_const_mul_pow_succ (4 / 5 : ℝ) 4 v)).add
      (hasDerivAt_const_mul_pow_succ (6 / 7 : ℝ) 6 v)).sub
      (hasDerivAt_const_mul_pow_succ (4 / 9 : ℝ) 8 v)).add
      (hasDerivAt_const_mul_pow_succ (1 / 11 : ℝ) 10 v))
  have htot := HasDerivAt.const_mul (315 / 256 : ℝ) ((hp0.add hp1).add hp2)
  convert htot using 1
  · ext x; simp
  · norm_num; ring

theorem phi4Bell_second_moment :
    ∫ v in (-1 : ℝ)..1, phi4Bell v * (5 / 4 + v / 4) ^ 2 = 69 / 44 := by
  have hcont : Continuous (fun v : ℝ => phi4Bell v * (5 / 4 + v / 4) ^ 2) := by
    unfold phi4Bell
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun v _ => hasDerivAt_phi4MomentAntideriv v) (hcont.intervalIntegrable (-1) 1)]
  unfold phi4MomentAntideriv
  norm_num

end RieszBellKernel

/-! ## 4. Landau Twisted Prime Weights, Riesz Multiplier, & Positivity-Transfer Functor -/

section PositivityTransferFunctor

/-- Nonnegativity of the Landau twisted prime-power weight
`c_n(χ, t₀) = Λ_n · ‖1 - χ_n · n^(-i t₀)‖²` (Equation 5.3). -/
theorem landau_twisted_weight_nonneg (Λ_n : ℝ) (hΛ : 0 ≤ Λ_n)
    (χ_n : ℂ) (n : ℕ) (_hn : 1 ≤ n) (t₀ : ℝ) :
    0 ≤ Λ_n * ‖1 - χ_n * (n : ℂ) ^ (-Complex.I * (t₀ : ℂ))‖ ^ 2 :=
  mul_nonneg hΛ (sq_nonneg _)

/-- Algebraic expansion of `‖1 - χ_n · n^(-i t₀)‖²` matching Equation (5.3). -/
theorem landau_twisted_weight_expansion (χ_n : ℂ) (n : ℕ) (t₀ : ℝ) :
    ‖1 - χ_n * (n : ℂ) ^ (-Complex.I * (t₀ : ℂ))‖ ^ 2 =
      1 + ‖χ_n * (n : ℂ) ^ (-Complex.I * (t₀ : ℂ))‖ ^ 2 -
        2 * (χ_n * (n : ℂ) ^ (-Complex.I * (t₀ : ℂ))).re := by
  set z : ℂ := χ_n * (n : ℂ) ^ (-Complex.I * (t₀ : ℂ))
  have hnorm : ‖(1 : ℂ) - z‖ ^ 2 = ((1 : ℂ) - z).re ^ 2 + ((1 : ℂ) - z).im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have hz : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  rw [hnorm, hz]
  simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, zero_sub, neg_sq]
  ring

/-- Positivity of the Riesz-`k` Mellin multiplier `C_k(σ) = k! / ∏_{j=0}^k (σ + j)`
for real `σ > 0` (Theorem 5.4(2)). -/
theorem riesz_mellin_multiplier_pos (k : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    0 < (k.factorial : ℝ) / ∏ j ∈ Finset.range (k + 1), (σ + (j : ℝ)) := by
  have hnum : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hden : 0 < ∏ j ∈ Finset.range (k + 1), (σ + (j : ℝ)) := by
    refine Finset.prod_pos fun j _ => ?_
    exact add_pos_of_pos_of_nonneg hσ (Nat.cast_nonneg j)
  exact div_pos hnum hden

/-- Principal-part negativity at a hypothetical real pole `σ_c > 0` of the Mellin–Laplace
transform `L_{χ, t₀}(σ)` as `σ → σ_c⁺`, yielding the Landau contradiction. -/
theorem landau_principal_part_neg (k m : ℕ) (hm : 1 ≤ m) {σ_c σ : ℝ}
    (hσc : 0 < σ_c) (hσ : σ_c < σ) :
    -((4 : ℝ) * (m : ℝ) *
        ((k.factorial : ℝ) / ∏ j ∈ Finset.range (k + 1), (σ_c + (j : ℝ)))) /
      (3 * (σ - σ_c)) < 0 := by
  have hCk := riesz_mellin_multiplier_pos k hσc
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hnum : 0 < 4 * (m : ℝ) *
      ((k.factorial : ℝ) / ∏ j ∈ Finset.range (k + 1), (σ_c + (j : ℝ))) := by positivity
  have hden : 0 < 3 * (σ - σ_c) := mul_pos (by norm_num) (sub_pos.mpr hσ)
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hnum) hden

/-- Object of the positivity category `HilbPos`: a positive spectral Radon/Borel measure `μ`
on `ℝ` defining the Weil–Bochner Hilbert space pairing in Fourier space. -/
structure HilbPosSystem where
  μ : MeasureTheory.Measure ℝ

/-- Weil–Bochner sesquilinear form acting in Fourier space `f = \hat{h₁}`, `g = \hat{h₂}`:
`W μ f g := ∫ ω : ℝ, f ω * conj (g ω) ∂μ`. -/
def weilForm (μ : MeasureTheory.Measure ℝ) (f g : ℝ → ℂ) : ℂ :=
  ∫ ω : ℝ, f ω * starRingEnd ℂ (g ω) ∂μ

/-- Conjugation reflection functor on `HilbPosSystem`, sending `μ` to `μ.map Neg.neg`
(corresponding to `χ ↦ \overline{χ}` and spatial reflection `h^∨(x) = h(-x)`). -/
def HilbPosSystem.conjReflect (S : HilbPosSystem) : HilbPosSystem :=
  ⟨S.μ.map Neg.neg⟩

/-- Direct sum of `HilbPosSystem` objects via measure addition `μ₁ + μ₂`. -/
def HilbPosSystem.directSum (S₁ S₂ : HilbPosSystem) : HilbPosSystem :=
  ⟨S₁.μ + S₂.μ⟩

theorem weilForm_hermitian (μ : MeasureTheory.Measure ℝ) (f g : ℝ → ℂ) :
    starRingEnd ℂ (weilForm μ f g) = weilForm μ g f := by
  unfold weilForm
  rw [← integral_conj]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  simp [mul_comm]

theorem weilForm_pos_semidefinite (μ : MeasureTheory.Measure ℝ) (f : ℝ → ℂ) :
    0 ≤ (weilForm μ f f).re ∧ (weilForm μ f f).im = 0 := by
  have h_pt : (fun ω => f ω * starRingEnd ℂ (f ω)) = (fun ω => ((‖f ω‖ ^ 2 : ℝ) : ℂ)) := by
    ext ω
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have h_eq : weilForm μ f f = ((∫ ω : ℝ, ‖f ω‖ ^ 2 ∂μ : ℝ) : ℂ) := by
    unfold weilForm
    rw [h_pt, integral_complex_ofReal]
  rw [h_eq]
  exact ⟨by simpa using MeasureTheory.integral_nonneg (fun ω => sq_nonneg ‖f ω‖),
    Complex.ofReal_im _⟩

theorem weilForm_translate_invariant (μ : MeasureTheory.Measure ℝ) (t : ℝ) (f g : ℝ → ℂ) :
    weilForm μ (fun ω => Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * f ω)
      (fun ω => Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * g ω) = weilForm μ f g := by
  unfold weilForm
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  have hexp :
      Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) *
          starRingEnd ℂ (Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))) = 1 := by
    rw [← Complex.exp_conj]
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
    rw [← Complex.exp_add]
    have hzero :
        Complex.I * (ω : ℂ) * (t : ℂ) + -Complex.I * (ω : ℂ) * (t : ℂ) = 0 := by ring
    rw [hzero, Complex.exp_zero]
  calc
    (Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * f ω) *
        starRingEnd ℂ (Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * g ω)
        = (Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) *
            starRingEnd ℂ (Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)))) *
            (f ω * starRingEnd ℂ (g ω)) := by
      simp only [map_mul]
      ring
    _ = f ω * starRingEnd ℂ (g ω) := by rw [hexp, one_mul]

theorem weilForm_conjugate_reflection_intertwining (μ : MeasureTheory.Measure ℝ)
    (f g : ℝ → ℂ) :
    weilForm (μ.map Neg.neg) f g =
      weilForm μ (fun ω => f (-ω)) (fun ω => g (-ω)) := by
  unfold weilForm
  exact integral_map_equiv (MeasurableEquiv.neg ℝ) (fun ω => f ω * starRingEnd ℂ (g ω))

theorem weilForm_conjugate_reflection_reflectEven (μ : MeasureTheory.Measure ℝ)
    (f g : ℝ → ℂ) :
    weilForm (μ.map Neg.neg) f g = weilForm μ (reflectEven f) (reflectEven g) :=
  weilForm_conjugate_reflection_intertwining μ f g

theorem weilForm_add_measures (μ₁ μ₂ : MeasureTheory.Measure ℝ) {f g : ℝ → ℂ}
    (h₁ : Integrable (fun ω => f ω * starRingEnd ℂ (g ω)) μ₁)
    (h₂ : Integrable (fun ω => f ω * starRingEnd ℂ (g ω)) μ₂) :
    weilForm (μ₁ + μ₂) f g = weilForm μ₁ f g + weilForm μ₂ f g := by
  unfold weilForm
  exact integral_add_measure h₁ h₂

/-- Strict Positivity Transfer: if `μ` assigns strictly positive mass to every singleton
of `Z` and `f` does not vanish identically on `Z` (with finite energy `∫ ‖f‖² dμ < ∞`),
then `0 < (weilForm μ f f).re`. -/
theorem weilForm_strict_pos_transfer (μ : MeasureTheory.Measure ℝ)
    {Z : Set ℝ} (_hZ_inf : Z.Infinite) (hμ_pos : ∀ ω ∈ Z, 0 < μ {ω})
    {f : ℝ → ℂ} (hf_int : Integrable (fun ω => ‖f ω‖ ^ 2) μ)
    (hf_nz : ¬ ∀ ω ∈ Z, f ω = 0) :
    0 < (weilForm μ f f).re := by
  have h_pt : (fun ω => f ω * starRingEnd ℂ (f ω)) = (fun ω => ((‖f ω‖ ^ 2 : ℝ) : ℂ)) := by
    ext ω
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have h_eq : (weilForm μ f f).re = ∫ ω : ℝ, ‖f ω‖ ^ 2 ∂μ := by
    unfold weilForm
    rw [h_pt, integral_complex_ofReal, Complex.ofReal_re]
  rw [h_eq, integral_pos_iff_support_of_nonneg (fun ω => sq_nonneg ‖f ω‖) hf_int]
  push Not at hf_nz
  rcases hf_nz with ⟨ω₀, hω₀Z, hω₀_ne⟩
  have hsupp_mem : ω₀ ∈ Function.support (fun ω => ‖f ω‖ ^ 2) := by
    simp only [Function.mem_support, ne_eq, sq_eq_zero_iff, norm_eq_zero]
    exact hω₀_ne
  have hsub : ({ω₀} : Set ℝ) ⊆ Function.support (fun ω => ‖f ω‖ ^ 2) :=
    Set.singleton_subset_iff.mpr hsupp_mem
  exact lt_of_lt_of_le (hμ_pos ω₀ hω₀Z) (measure_mono hsub)

/-- Paley–Wiener / Riemann–von Mangoldt version of strict positivity transfer:
when `Z` is infinite (e.g. critical-line zeros of `L(s, χ)`) and `f` has at most finitely
many zeros on `Z` (e.g. a nonzero Paley–Wiener Fourier transform restricted to `Z ∩ [-R, R]`),
`0 < (weilForm μ f f).re`. -/
theorem weilForm_strict_pos_of_infinite_pos_mass_finite_zeros
    (μ : MeasureTheory.Measure ℝ) {Z : Set ℝ} (hZ_inf : Z.Infinite)
    (hμ_pos : ∀ ω ∈ Z, 0 < μ {ω}) {f : ℝ → ℂ}
    (hf_int : Integrable (fun ω => ‖f ω‖ ^ 2) μ)
    (hf_fin : (Z ∩ {ω : ℝ | f ω = 0}).Finite) :
    0 < (weilForm μ f f).re := by
  refine weilForm_strict_pos_transfer μ hZ_inf hμ_pos hf_int ?_
  intro hvan
  have hsub : Z ⊆ Z ∩ {ω : ℝ | f ω = 0} := fun ω hω => ⟨hω, hvan ω hω⟩
  exact hZ_inf (hf_fin.subset hsub)

/-- `N × N` Weil–Bochner Hermitian Gram matrix `[W μ (f a) (f b)]_{a,b}` (Corollary 5.5(b)). -/
def weilGramMatrix (μ : MeasureTheory.Measure ℝ) {N : ℕ} (f : Fin N → ℝ → ℂ) :
    Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun a b => weilForm μ (f a) (f b)

theorem weilGramMatrix_isHermitian (μ : MeasureTheory.Measure ℝ) {N : ℕ}
    (f : Fin N → ℝ → ℂ) :
    (weilGramMatrix μ f).IsHermitian := by
  ext a b
  simpa [weilGramMatrix, Matrix.conjTranspose_apply] using weilForm_hermitian μ (f b) (f a)

theorem weilGramMatrix_quad_form_eq (μ : MeasureTheory.Measure ℝ) {N : ℕ}
    (f : Fin N → ℝ → ℂ)
    (h_int : ∀ a b : Fin N, Integrable (fun ω => f a ω * starRingEnd ℂ (f b ω)) μ)
    (c : Fin N → ℂ) :
    (∑ a : Fin N, ∑ b : Fin N, c a * starRingEnd ℂ (c b) * weilGramMatrix μ f a b) =
      weilForm μ (fun ω => ∑ a : Fin N, c a * f a ω)
        (fun ω => ∑ b : Fin N, c b * f b ω) := by
  unfold weilGramMatrix weilForm
  simp only [Matrix.of_apply]
  have h_inner :
      (fun ω => (∑ a : Fin N, c a * f a ω) * starRingEnd ℂ (∑ b : Fin N, c b * f b ω)) =
        (fun ω => ∑ a : Fin N, ∑ b : Fin N,
          (c a * starRingEnd ℂ (c b)) • (f a ω * starRingEnd ℂ (f b ω))) := by
    ext ω
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [map_mul, smul_eq_mul]
    ring
  calc
    ∑ a : Fin N, ∑ b : Fin N,
        c a * starRingEnd ℂ (c b) * ∫ ω : ℝ, f a ω * starRingEnd ℂ (f b ω) ∂μ
        = ∑ a : Fin N, ∑ b : Fin N,
            ∫ ω : ℝ, (c a * starRingEnd ℂ (c b)) • (f a ω * starRingEnd ℂ (f b ω)) ∂μ := by
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [← smul_eq_mul, ← integral_smul]
    _ = ∑ a : Fin N,
          ∫ ω : ℝ, ∑ b : Fin N,
            (c a * starRingEnd ℂ (c b)) • (f a ω * starRingEnd ℂ (f b ω)) ∂μ := by
      refine Finset.sum_congr rfl fun a _ => ?_
      exact (integral_finsetSum Finset.univ (fun b _ =>
        (h_int a b).smul (c a * starRingEnd ℂ (c b)))).symm
    _ = ∫ ω : ℝ, ∑ a : Fin N, ∑ b : Fin N,
          (c a * starRingEnd ℂ (c b)) • (f a ω * starRingEnd ℂ (f b ω)) ∂μ :=
      (integral_finsetSum Finset.univ (fun a _ =>
        integrable_finsetSum Finset.univ fun b _ =>
          (h_int a b).smul (c a * starRingEnd ℂ (c b)))).symm
    _ = ∫ ω : ℝ, (∑ a : Fin N, c a * f a ω) * starRingEnd ℂ (∑ b : Fin N, c b * f b ω) ∂μ := by
      rw [← h_inner]

/-- Corollary 5.5(b): Strict positive-definiteness of the finite `N × N` Weil–Bochner
Gram matrix `[W μ (f a) (f b)]_{a,b}` when nonzero linear combinations of `{f_a}` do not
vanish identically on an infinite positive-mass spectrum `Z`. -/
theorem weilGramMatrix_strict_pos_def (μ : MeasureTheory.Measure ℝ) {N : ℕ}
    (f : Fin N → ℝ → ℂ) {Z : Set ℝ} (hZ_inf : Z.Infinite) (hμ_pos : ∀ ω ∈ Z, 0 < μ {ω})
    (h_int : ∀ a b : Fin N, Integrable (fun ω => f a ω * starRingEnd ℂ (f b ω)) μ)
    (h_indep : ∀ c : Fin N → ℂ, c ≠ 0 → ¬ ∀ ω ∈ Z, ∑ a : Fin N, c a * f a ω = 0)
    {c : Fin N → ℂ} (hc : c ≠ 0) :
    0 < (∑ a : Fin N, ∑ b : Fin N, c a * starRingEnd ℂ (c b) * weilGramMatrix μ f a b).re := by
  rw [weilGramMatrix_quad_form_eq μ f h_int c]
  have hcomb_int :
      Integrable (fun ω => ‖∑ a : Fin N, c a * f a ω‖ ^ 2) μ := by
    have hprod_int :
        Integrable (fun ω =>
          (∑ a : Fin N, c a * f a ω) * starRingEnd ℂ (∑ b : Fin N, c b * f b ω)) μ := by
      have h_eq :
          (fun ω => (∑ a : Fin N, c a * f a ω) * starRingEnd ℂ (∑ b : Fin N, c b * f b ω)) =
            (fun ω => ∑ a : Fin N, ∑ b : Fin N,
              (c a * starRingEnd ℂ (c b)) • (f a ω * starRingEnd ℂ (f b ω))) := by
        ext ω
        rw [map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        simp only [map_mul, smul_eq_mul]
        ring
      rw [h_eq]
      exact integrable_finsetSum Finset.univ fun a _ =>
        integrable_finsetSum Finset.univ fun b _ => (h_int a b).smul (c a * starRingEnd ℂ (c b))
    have hre :
        (fun ω => ‖∑ a : Fin N, c a * f a ω‖ ^ 2) =
          (fun ω => Complex.reCLM
            ((∑ a : Fin N, c a * f a ω) * starRingEnd ℂ (∑ b : Fin N, c b * f b ω))) := by
      ext ω
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.reCLM_apply, Complex.ofReal_re]
    rw [hre]
    exact Complex.reCLM.integrable_comp hprod_int
  exact weilForm_strict_pos_transfer μ hZ_inf hμ_pos hcomb_int (h_indep c hc)

/-- Functorial packaging of `ΘPos` → `HilbPos` (Theorem 5.4): an object carrying an
`m`-step unitary theta-lift chain `Θ`, positive spectral measure `μ`, infinite positive-mass
critical spectrum `Z`, and the induced `HilbPosSystem`. -/
structure ThetaPosData where
  m : ℕ
  H : ℕ → Type
  [normed : ∀ k, NormedAddCommGroup (H k)]
  [inner : ∀ k, InnerProductSpace ℂ (H k)]
  [complete : ∀ k, CompleteSpace (H k)]
  Θ : ∀ k, H k →L[ℂ] H (k + 1)
  spectralMeasure : MeasureTheory.Measure ℝ
  spectrum : Set ℝ
  spectrum_infinite : spectrum.Infinite
  spectrum_pos_mass : ∀ ω ∈ spectrum, 0 < spectralMeasure {ω}

attribute [instance] ThetaPosData.normed ThetaPosData.inner ThetaPosData.complete

/-- The Positivity-Transfer Functor `PT : ThetaPos → HilbPos` on objects. -/
def positivityTransfer (X : ThetaPosData) : HilbPosSystem :=
  ⟨X.spectralMeasure⟩

theorem positivityTransfer_weil_strict_pos (X : ThetaPosData) {f : ℝ → ℂ}
    (hf_int : Integrable (fun ω => ‖f ω‖ ^ 2) (positivityTransfer X).μ)
    (hf_nz : ¬ ∀ ω ∈ X.spectrum, f ω = 0) :
    0 < (weilForm (positivityTransfer X).μ f f).re :=
  weilForm_strict_pos_transfer X.spectralMeasure X.spectrum_infinite X.spectrum_pos_mass
    hf_int hf_nz

end PositivityTransferFunctor

end HilbertPolyaAlpoge

end
