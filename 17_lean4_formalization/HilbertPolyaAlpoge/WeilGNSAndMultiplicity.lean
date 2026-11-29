module

public import HilbertPolyaAlpoge.CoreDefs
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.Quotient.Basic

@[expose] public section

/-!
# Weil–GNS Quotient, Multiplicity Drop, Fejér–Weil Limit, and Graded Fock–Weil Operator

Formalizes Sections 6 and 7 (HP-III) of the paper:
* **Weil–GNS Quotient Isometry** (Theorem 6.3 & 7.1(1)):
  Weighted Hilbert space `WeightedL2 ι m := lp (fun _ : ι => ℂ) 2`, isometric weighted Fourier
  embedding `weightedFourierMap`, and the injective inner-product-preserving quotient map
  `V ⧸ LinearMap.ker Φ →ₗ[ℂ] lp (fun _ : ι => ℂ) 2`.
* **Multiplicity Drop Obstruction** (Theorem 7.1(2) / `thm:m04-multiplicity-drop`):
  Scalar diagonal multiplication operator `multOp γ` and proof that every scalar eigenspace
  has `Module.finrank ℂ _ ≤ 1`, strictly collapsing any multiplicity `m i₀ ≥ 2` to `1`.
* **Arithmetic Fejér–Weil Spectral Multiplicity Theorem** (Theorem 7.2 / `thm:m04-fejer-multiplicity`):
  Exact tent Fourier integral `fejerKernelHat_fourier_integral`, positivity/unit-bound/decay
  estimates, dominated convergence limit `fejer_weil_multiplicity_limit`, and non-cancellation
  of off-line Laplace pole residues `laplace_residue_non_cancellation`.
* **Multiplicity-Exact Graded Arithmetic Fock–Weil Operator** (Theorem 7.4 / `thm:m04-graded-fock-hp`):
  Graded Hilbert space `GradedFockSpace m` over `FockIndex m`, symmetric operator `H_fock`,
  absence of nilpotent blocks `H_fock_no_nilpotent_blocks`, Hilbert–Schmidt resolvent condition
  `H_fock_hilbert_schmidt_resolvent`, exact eigenspace dimension `H_fock_exact_multiplicity`,
  and exact Hilbert–Pólya trace formula `H_fock_exact_trace_formula`.
-/

noncomputable section

open Complex Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate Topology ENNReal lp

namespace HilbertPolyaAlpoge

/-! ## 1. Weil–GNS Quotient Isometry (Theorem 6.3 & 7.1(1)) -/

/-- Weighted `ℓ²` sequence space indexed by discrete zero ordinates `ι` with multiplicities `m`,
realized isometrically via coordinate scaling inside `lp (fun _ : ι => ℂ) 2`. -/
abbrev WeightedL2 (ι : Type*) (_m : ι → ℕ+) : Type _ := lp (fun _ : ι => ℂ) 2

/-- Coordinatewise isometric scaling `a i ↦ √(m i) * a i` from `ℓ²(ι, m)` to `ℓ²(ι)`. -/
def weightedScale {ι : Type*} (m : ι → ℕ+) (a : ι → ℂ) (i : ι) : ℂ :=
  ((Real.sqrt (m i : ℝ)) : ℂ) * a i

theorem memℓp_weightedScale {ι : Type*} (m : ι → ℕ+) {a : ι → ℂ}
    (ha : Summable (fun i => (m i : ℝ) * ‖a i‖ ^ 2)) :
    Memℓp (weightedScale m a) 2 := by
  apply memℓp_gen
  convert ha using 1
  ext i
  simp only [weightedScale, ENNReal.toReal_ofNat, Real.rpow_two, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]

/-- Embed a square-summable raw coordinate vector `a : ι → ℂ` into `WeightedL2 ι m`. -/
def toWeightedL2 {ι : Type*} (m : ι → ℕ+) (a : ι → ℂ)
    (ha : Summable (fun i => (m i : ℝ) * ‖a i‖ ^ 2)) : WeightedL2 ι m :=
  ⟨weightedScale m a, memℓp_weightedScale m ha⟩

@[simp]
theorem toWeightedL2_apply {ι : Type*} (m : ι → ℕ+) (a : ι → ℂ)
    (ha : Summable (fun i => (m i : ℝ) * ‖a i‖ ^ 2)) (i : ι) :
    toWeightedL2 m a ha i = ((Real.sqrt (m i : ℝ)) : ℂ) * a i := rfl

theorem weightedL2_inner_toWeightedL2 {ι : Type*} (m : ι → ℕ+) {a₁ a₂ : ι → ℂ}
    (ha₁ : Summable (fun i => (m i : ℝ) * ‖a₁ i‖ ^ 2))
    (ha₂ : Summable (fun i => (m i : ℝ) * ‖a₂ i‖ ^ 2)) :
    ⟪toWeightedL2 m a₁ ha₁, toWeightedL2 m a₂ ha₂⟫_ℂ =
      ∑' i : ι, (m i : ℂ) * ⟪a₁ i, a₂ i⟫_ℂ := by
  rw [lp.inner_eq_tsum]
  refine tsum_congr fun i => ?_
  change ⟪((Real.sqrt (m i : ℝ)) : ℂ) * a₁ i, ((Real.sqrt (m i : ℝ)) : ℂ) * a₂ i⟫_ℂ =
    (m i : ℂ) * ⟪a₁ i, a₂ i⟫_ℂ
  rw [← smul_eq_mul, ← smul_eq_mul, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
    ← mul_assoc]
  congr 1
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]
  norm_cast

theorem norm_sq_toWeightedL2 {ι : Type*} (m : ι → ℕ+) {a : ι → ℂ}
    (ha : Summable (fun i => (m i : ℝ) * ‖a i‖ ^ 2)) :
    ‖toWeightedL2 m a ha‖ ^ 2 = ∑' i : ι, (m i : ℝ) * ‖a i‖ ^ 2 := by
  have hp : 0 < (2 : ℝ≥0∞).toReal := by simp
  have h := lp.norm_rpow_eq_tsum hp (toWeightedL2 m a ha)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h
  rw [h]
  refine tsum_congr fun i => ?_
  simp only [toWeightedL2_apply, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]

/-- Weighted Fourier map `Φ : V →ₗ[ℂ] WeightedL2 ι m` built from raw Fourier evaluation
`Φ_raw : V →ₗ[ℂ] (ι → ℂ)` satisfying weighted `ℓ²` summability. -/
def weightedFourierMap {V ι : Type*} [AddCommGroup V] [Module ℂ V]
    (m : ι → ℕ+) (Φ_raw : V →ₗ[ℂ] (ι → ℂ))
    (h_sum : ∀ v : V, Summable (fun i => (m i : ℝ) * ‖Φ_raw v i‖ ^ 2)) :
    V →ₗ[ℂ] WeightedL2 ι m where
  toFun v := toWeightedL2 m (Φ_raw v) (h_sum v)
  map_add' u v := by
    ext i
    simp [map_add, mul_add]
  map_smul' c v := by
    ext i
    simp [map_smul, smul_eq_mul]
    ring

theorem weightedFourierMap_inner {V ι : Type*} [AddCommGroup V] [Module ℂ V]
    (m : ι → ℕ+) (Φ_raw : V →ₗ[ℂ] (ι → ℂ))
    (h_sum : ∀ v : V, Summable (fun i => (m i : ℝ) * ‖Φ_raw v i‖ ^ 2)) (v₁ v₂ : V) :
    ⟪weightedFourierMap m Φ_raw h_sum v₁, weightedFourierMap m Φ_raw h_sum v₂⟫_ℂ =
      ∑' i : ι, (m i : ℂ) * ⟪Φ_raw v₁ i, Φ_raw v₂ i⟫_ℂ :=
  weightedL2_inner_toWeightedL2 m (h_sum v₁) (h_sum v₂)

theorem weightedFourierMap_mem_ker_iff {V ι : Type*} [AddCommGroup V] [Module ℂ V]
    (m : ι → ℕ+) (Φ_raw : V →ₗ[ℂ] (ι → ℂ))
    (h_sum : ∀ v : V, Summable (fun i => (m i : ℝ) * ‖Φ_raw v i‖ ^ 2)) (v : V) :
    v ∈ LinearMap.ker (weightedFourierMap m Φ_raw h_sum) ↔ ∀ i : ι, Φ_raw v i = 0 := by
  rw [LinearMap.mem_ker, lp.ext_iff, funext_iff]
  simp only [weightedFourierMap, LinearMap.coe_mk, AddHom.coe_mk, toWeightedL2_apply,
    lp.coeFn_zero, Pi.zero_apply]
  refine forall_congr' fun i => ?_
  have hsqrt_pos : 0 < Real.sqrt (m i : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (m i).pos)
  have hsqrt_ne : ((Real.sqrt (m i : ℝ)) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsqrt_pos.ne'
  simp [hsqrt_ne]

/-- The Weil–GNS sesquilinear form induced by `Φ : V →ₗ[ℂ] lp (fun _ : ι => ℂ) 2`. -/
def weilGNSForm {V ι : Type*} [AddCommGroup V] [Module ℂ V]
    (Φ : V →ₗ[ℂ] lp (fun _ : ι => ℂ) 2) (v₁ v₂ : V) : ℂ :=
  ⟪Φ v₁, Φ v₂⟫_ℂ

/-- The Weil–GNS quotient map `V ⧸ LinearMap.ker Φ →ₗ[ℂ] lp (fun _ : ι => ℂ) 2`. -/
def weilGNSQuotientMap {V ι : Type*} [AddCommGroup V] [Module ℂ V]
    (Φ : V →ₗ[ℂ] lp (fun _ : ι => ℂ) 2) :
    (V ⧸ LinearMap.ker Φ) →ₗ[ℂ] lp (fun _ : ι => ℂ) 2 :=
  (LinearMap.ker Φ).liftQ Φ le_rfl

@[simp]
theorem weilGNSQuotientMap_mk {V ι : Type*} [AddCommGroup V] [Module ℂ V]
    (Φ : V →ₗ[ℂ] lp (fun _ : ι => ℂ) 2) (v : V) :
    weilGNSQuotientMap Φ (Submodule.Quotient.mk v) = Φ v := rfl

theorem weilGNSQuotientMap_injective {V ι : Type*} [AddCommGroup V] [Module ℂ V]
    (Φ : V →ₗ[ℂ] lp (fun _ : ι => ℂ) 2) :
    Function.Injective (weilGNSQuotientMap Φ) := by
  rw [← LinearMap.ker_eq_bot]
  exact Submodule.ker_liftQ_eq_bot (LinearMap.ker Φ) Φ le_rfl le_rfl

theorem weilGNSQuotientMap_preserves_inner {V ι : Type*} [AddCommGroup V] [Module ℂ V]
    (Φ : V →ₗ[ℂ] lp (fun _ : ι => ℂ) 2) (v₁ v₂ : V) :
    ⟪weilGNSQuotientMap Φ (Submodule.Quotient.mk v₁),
      weilGNSQuotientMap Φ (Submodule.Quotient.mk v₂)⟫_ℂ = ⟪Φ v₁, Φ v₂⟫_ℂ := rfl

theorem weilGNSQuotientMap_preserves_norm {V ι : Type*} [AddCommGroup V] [Module ℂ V]
    (Φ : V →ₗ[ℂ] lp (fun _ : ι => ℂ) 2) (v : V) :
    ‖weilGNSQuotientMap Φ (Submodule.Quotient.mk v)‖ = ‖Φ v‖ := rfl

theorem mem_ker_iff_inner_self_eq_zero {V ι : Type*} [AddCommGroup V] [Module ℂ V]
    (Φ : V →ₗ[ℂ] lp (fun _ : ι => ℂ) 2) (v : V) :
    v ∈ LinearMap.ker Φ ↔ ⟪Φ v, Φ v⟫_ℂ = 0 := by
  rw [LinearMap.mem_ker, ← inner_self_eq_zero (𝕜 := ℂ)]

theorem weilGNS_nondegenerate_of_raw_injective {V ι : Type*} [AddCommGroup V] [Module ℂ V]
    (m : ι → ℕ+) (Φ_raw : V →ₗ[ℂ] (ι → ℂ))
    (h_sum : ∀ v : V, Summable (fun i => (m i : ℝ) * ‖Φ_raw v i‖ ^ 2))
    (hinj : Function.Injective Φ_raw) :
    LinearMap.ker (weightedFourierMap m Φ_raw h_sum) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro v hv
  rw [weightedFourierMap_mem_ker_iff] at hv
  exact hinj (funext fun i => by simp [hv i])

/-! ## 2. Multiplicity Drop Obstruction Theorem (Theorem 7.1(2) / `thm:m04-multiplicity-drop`) -/

/-- Coordinatewise scalar multiplication action `(γ i : ℂ) * f i`. -/
def multOpFun {ι : Type*} (γ : ι → ℝ) (f : ι → ℂ) (i : ι) : ℂ :=
  (γ i : ℂ) * f i

/-- Maximal Hilbert-space domain of the scalar diagonal multiplication operator `M_γ`. -/
def multOpDomain {ι : Type*} (γ : ι → ℝ) : Submodule ℂ (lp (fun _ : ι => ℂ) 2) where
  carrier := {f : lp (fun _ : ι => ℂ) 2 | Memℓp (multOpFun γ f) 2}
  zero_mem' := by
    change Memℓp (multOpFun γ (0 : lp (fun _ : ι => ℂ) 2)) 2
    have hzero : multOpFun γ (0 : lp (fun _ : ι => ℂ) 2) = 0 := by
      ext i; simp [multOpFun]
    rw [hzero]
    exact zero_memℓp
  add_mem' {f g} hf hg := by
    change Memℓp (multOpFun γ (f + g)) 2
    have hadd : multOpFun γ (f + g) = multOpFun γ f + multOpFun γ g := by
      ext i; simp [multOpFun, mul_add]
    rw [hadd]
    exact Memℓp.add hf hg
  smul_mem' c {f} hf := by
    change Memℓp (multOpFun γ (c • f)) 2
    have hsmul : multOpFun γ (c • f) = c • multOpFun γ f := by
      ext i; simp [multOpFun, smul_eq_mul]; ring
    rw [hsmul]
    exact Memℓp.const_smul hf c

/-- Scalar diagonal multiplication operator `M_γ : multOpDomain γ →ₗ[ℂ] lp (fun _ : ι => ℂ) 2`. -/
def multOp {ι : Type*} (γ : ι → ℝ) : multOpDomain γ →ₗ[ℂ] lp (fun _ : ι => ℂ) 2 where
  toFun f := ⟨multOpFun γ f.1, f.2⟩
  map_add' f g := by
    ext i
    change (γ i : ℂ) * (f + g).1 i = (γ i : ℂ) * f.1 i + (γ i : ℂ) * g.1 i
    simp [mul_add]
  map_smul' c f := by
    ext i
    simp [multOpFun, lp.coeFn_smul, smul_eq_mul]
    ring

/-- Scalar coordinate eigenspace `{f : ι → ℂ // ∀ i, (γ i : ℂ) * f i = (lam : ℂ) * f i}`. -/
def scalarEigenspace {ι : Type*} (γ : ι → ℝ) (lam : ℝ) : Submodule ℂ (ι → ℂ) where
  carrier := {f : ι → ℂ | ∀ i, (γ i : ℂ) * f i = (lam : ℂ) * f i}
  zero_mem' i := by simp
  add_mem' {f g} hf hg i := by
    simp only [Pi.add_apply, mul_add, hf i, hg i]
  smul_mem' c {f} hf i := by
    simp only [Pi.smul_apply, smul_eq_mul]
    calc
      (γ i : ℂ) * (c * f i) = c * ((γ i : ℂ) * f i) := by ring
      _ = c * ((lam : ℂ) * f i) := by rw [hf i]
      _ = (lam : ℂ) * (c * f i) := by ring

/-- Hilbert-space eigenspace inside `lp (fun _ : ι => ℂ) 2` for scalar multiplication by `γ`. -/
def lpEigenspace {ι : Type*} (γ : ι → ℝ) (lam : ℝ) :
    Submodule ℂ (lp (fun _ : ι => ℂ) 2) where
  carrier := {f : lp (fun _ : ι => ℂ) 2 | ∀ i, (γ i : ℂ) * f i = (lam : ℂ) * f i}
  zero_mem' i := by simp
  add_mem' {f g} hf hg i := by
    simp only [lp.coeFn_add, Pi.add_apply, mul_add, hf i, hg i]
  smul_mem' c {f} hf i := by
    simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    calc
      (γ i : ℂ) * (c * f i) = c * ((γ i : ℂ) * f i) := by ring
      _ = c * ((lam : ℂ) * f i) := by rw [hf i]
      _ = (lam : ℂ) * (c * f i) := by ring

theorem scalarEigenspace_eq_zero_of_ne {ι : Type*} {γ : ι → ℝ} {lam : ℝ}
    (f : scalarEigenspace γ lam) {i : ι} (hi : γ i ≠ lam) : f.1 i = 0 := by
  have hmul : ((γ i : ℂ) - (lam : ℂ)) * f.1 i = 0 := by
    have := f.2 i
    linear_combination this
  have hdiff : (γ i : ℂ) - (lam : ℂ) ≠ 0 := by
    intro h0
    apply hi
    exact Complex.ofReal_injective (sub_eq_zero.mp h0)
  exact (mul_eq_zero.mp hmul).resolve_left hdiff

/-- Every scalar eigenspace of `M_γ` has dimension at most `1`. -/
theorem multiplicity_drop_scalar_le_one {ι : Type*} {γ : ι → ℝ} (hγ : Function.Injective γ)
    (lam : ℝ) : Module.finrank ℂ (scalarEigenspace γ lam) ≤ 1 := by
  classical
  by_cases h : ∃ i₀ : ι, γ i₀ = lam
  · obtain ⟨i₀, hi₀⟩ := h
    let e₀ : scalarEigenspace γ lam := ⟨Pi.single i₀ 1, by
      intro i
      by_cases hi : i = i₀
      · subst hi; simp [hi₀]
      · simp [Pi.single_eq_of_ne hi]⟩
    refine _root_.finrank_le_one e₀ fun w => ⟨w.1 i₀, ?_⟩
    ext i
    change w.1 i₀ * e₀.1 i = w.1 i
    by_cases hi : i = i₀
    · subst hi; simp [e₀]
    · have hne : γ i ≠ lam := fun hgi => hi (hγ (hgi.trans hi₀.symm))
      simp [e₀, Pi.single_eq_of_ne hi, scalarEigenspace_eq_zero_of_ne w hne]
  · refine _root_.finrank_le_one (0 : scalarEigenspace γ lam) fun w => ⟨0, ?_⟩
    rw [zero_smul]
    ext i
    have hne : γ i ≠ lam := fun hgi => h ⟨i, hgi⟩
    exact (scalarEigenspace_eq_zero_of_ne w hne).symm

/-- Linear equivalence from `scalarEigenspace γ lam` to `ℂ` when `γ i₀ = lam`. -/
def scalarEigenspaceEquivOfEq {ι : Type*} {γ : ι → ℝ} (hγ : Function.Injective γ)
    {lam : ℝ} {i₀ : ι} (hi₀ : γ i₀ = lam) :
    scalarEigenspace γ lam ≃ₗ[ℂ] ℂ where
  toFun f := f.1 i₀
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun c := ⟨by classical exact Pi.single i₀ c, by
    classical
    intro i
    by_cases hi : i = i₀
    · subst hi; simp [hi₀]
    · simp [Pi.single_eq_of_ne hi]⟩
  left_inv f := by
    classical
    ext i
    by_cases hi : i = i₀
    · subst hi; simp
    · have hne : γ i ≠ lam := fun hgi => hi (hγ (hgi.trans hi₀.symm))
      simp [Pi.single_eq_of_ne hi, scalarEigenspace_eq_zero_of_ne f hne]
  right_inv c := by classical simp

/-- Multiplicity Drop Witness: whenever a zero `γ i₀ = lam` has analytic multiplicity
`m i₀ ≥ 2`, the scalar eigenspace has dimension `1 < m i₀`. -/
theorem multiplicity_drop_witness {ι : Type*} {γ : ι → ℝ} (hγ : Function.Injective γ)
    (m : ι → ℕ+) {lam : ℝ} (h : ∃ i₀ : ι, γ i₀ = lam ∧ 2 ≤ (m i₀ : ℕ)) :
    Module.finrank ℂ (scalarEigenspace γ lam) = 1 ∧
      ∃ i₀ : ι, γ i₀ = lam ∧ Module.finrank ℂ (scalarEigenspace γ lam) < (m i₀ : ℕ) := by
  obtain ⟨i₀, hi₀, hm⟩ := h
  have hfin : Module.finrank ℂ (scalarEigenspace γ lam) = 1 := by
    rw [(scalarEigenspaceEquivOfEq hγ hi₀).finrank_eq, Module.finrank_self]
  exact ⟨hfin, i₀, hi₀, by omega⟩

/-- The `lp` eigenspace `lpEigenspace γ lam` likewise has dimension at most `1`. -/
theorem multiplicity_drop_lp_le_one {ι : Type*} {γ : ι → ℝ} (hγ : Function.Injective γ)
    (lam : ℝ) : Module.finrank ℂ (lpEigenspace γ lam) ≤ 1 := by
  classical
  by_cases h : ∃ i₀ : ι, γ i₀ = lam
  · obtain ⟨i₀, hi₀⟩ := h
    let e₀ : lpEigenspace γ lam := ⟨lp.single 2 i₀ (1 : ℂ), by
      intro i
      rw [lp.coeFn_single]
      by_cases hi : i = i₀
      · subst hi; simp [hi₀]
      · simp [Pi.single_eq_of_ne hi]⟩
    refine _root_.finrank_le_one e₀ fun w => ⟨w.1 i₀, ?_⟩
    ext i
    change w.1 i₀ * e₀.1 i = w.1 i
    have hsingle : e₀.1 i = Pi.single (M := fun _ : ι => ℂ) i₀ (1 : ℂ) i := rfl
    rw [hsingle]
    by_cases hi : i = i₀
    · subst hi; simp
    · have hne : γ i ≠ lam := fun hgi => hi (hγ (hgi.trans hi₀.symm))
      have hmul : ((γ i : ℂ) - (lam : ℂ)) * w.1 i = 0 := by
        have := w.2 i; linear_combination this
      have hdiff : (γ i : ℂ) - (lam : ℂ) ≠ 0 :=
        fun h0 => hne (Complex.ofReal_injective (sub_eq_zero.mp h0))
      have hwi : w.1 i = 0 := (mul_eq_zero.mp hmul).resolve_left hdiff
      simp [Pi.single_eq_of_ne hi, hwi]
  · refine _root_.finrank_le_one (0 : lpEigenspace γ lam) fun w => ⟨0, ?_⟩
    rw [zero_smul]
    ext i
    have hne : γ i ≠ lam := fun hgi => h ⟨i, hgi⟩
    have hmul : ((γ i : ℂ) - (lam : ℂ)) * w.1 i = 0 := by
      have := w.2 i; linear_combination this
    have hdiff : (γ i : ℂ) - (lam : ℂ) ≠ 0 :=
      fun h0 => hne (Complex.ofReal_injective (sub_eq_zero.mp h0))
    exact ((mul_eq_zero.mp hmul).resolve_left hdiff).symm

/-! ## 3. Arithmetic Fejér–Weil Spectral Multiplicity Theorem (Theorem 7.2 / `thm:m04-fejer-multiplicity`) -/

/-- Fourier transform of the Fejér–Weil tent wavepacket `k_{T,λ}`:
`fejerKernelHat T u = (sin (T * u / 2) / (T * u / 2))^2` for `u ≠ 0` and `1` at `u = 0`. -/
def fejerKernelHat (T u : ℝ) : ℝ :=
  if u = 0 then 1 else (Real.sin (T * u / 2) / (T * u / 2)) ^ 2

@[simp]
theorem fejerKernelHat_zero (T : ℝ) : fejerKernelHat T 0 = 1 := by
  simp [fejerKernelHat]

theorem fejerKernelHat_nonneg (T u : ℝ) : 0 ≤ fejerKernelHat T u := by
  by_cases hu : u = 0
  · simp [fejerKernelHat, hu]
  · simp [fejerKernelHat, hu, sq_nonneg]

theorem fejerKernelHat_le_one (T u : ℝ) : fejerKernelHat T u ≤ 1 := by
  by_cases hu : u = 0
  · simp [fejerKernelHat, hu]
  · simp only [fejerKernelHat, hu, ↓reduceIte]
    rw [div_pow]
    exact div_le_one_of_le₀ Real.sin_sq_le_sq (sq_nonneg _)

theorem fejerKernelHat_decay {T u : ℝ} (hu : u ≠ 0) (hT : 0 < T) :
    fejerKernelHat T u ≤ 4 / (T ^ 2 * u ^ 2) := by
  simp only [fejerKernelHat, hu, ↓reduceIte, div_pow]
  have hden : (T * u) ^ 2 / 2 ^ 2 = T ^ 2 * u ^ 2 / 4 := by ring
  have hpos : 0 < T ^ 2 * u ^ 2 := by positivity
  rw [hden, div_div_eq_mul_div]
  have hsin : Real.sin (T * u / 2) ^ 2 ≤ 1 := Real.sin_sq_le_one _
  calc
    Real.sin (T * u / 2) ^ 2 * 4 / (T ^ 2 * u ^ 2)
        ≤ 1 * 4 / (T ^ 2 * u ^ 2) := by gcongr
    _ = 4 / (T ^ 2 * u ^ 2) := by ring

/-- Exact Fourier transform of the tent wavepacket on `[-T, T]` for `T > 0`. -/
theorem fejerKernelHat_fourier_integral {T : ℝ} (hT : 0 < T) (u : ℝ) :
    (∫ x in (-T)..T,
      ((1 / T * (1 - |x| / T) : ℝ) : ℂ) * Complex.exp (Complex.I * (u : ℂ) * x)) =
      (fejerKernelHat T u : ℂ) := by
  let g : ℝ → ℂ := fun x =>
    ((1 / T * (1 - |x| / T) : ℝ) : ℂ) * Complex.exp (Complex.I * (u : ℂ) * (x : ℂ))
  have hg_cont : Continuous g := by
    refine Continuous.mul ?_ ?_
    · exact Complex.continuous_ofReal.comp
        (continuous_const.mul (continuous_const.sub (continuous_abs.div_const T)))
    · exact Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  have hint_neg : IntervalIntegrable g volume (-T) 0 :=
    hg_cont.intervalIntegrable (-T) 0
  have hint_pos : IntervalIntegrable g volume 0 T :=
    hg_cont.intervalIntegrable 0 T
  have hsplit : (∫ x in (-T)..T, g x) =
      (∫ x in (-T)..0, g x) + (∫ x in (0 : ℝ)..T, g x) :=
    (intervalIntegral.integral_add_adjacent_intervals hint_neg hint_pos).symm
  let g_neg : ℝ → ℂ := fun x =>
    ((1 / T * (1 + x / T) : ℝ) : ℂ) * Complex.exp (Complex.I * (u : ℂ) * (x : ℂ))
  let g_pos : ℝ → ℂ := fun x =>
    ((1 / T * (1 - x / T) : ℝ) : ℂ) * Complex.exp (Complex.I * (u : ℂ) * (x : ℂ))
  have hcongr_neg : (∫ x in (-T)..0, g x) = ∫ x in (-T)..0, g_neg x := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le (by linarith : -T ≤ 0)] at hx
    simp only [g, g_neg, abs_of_nonpos hx.2, neg_div, sub_neg_eq_add]
  have hcongr_pos : (∫ x in (0 : ℝ)..T, g x) = ∫ x in (0 : ℝ)..T, g_pos x := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le hT.le] at hx
    simp only [g, g_pos, abs_of_nonneg hx.1]
  have hT_ne : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.ne'
  by_cases hu : u = 0
  · subst hu
    have h_neg0 : (∫ x in (-T)..0, g_neg x) = (1 / 2 : ℂ) := by
      let F_neg : ℝ → ℂ := fun x => ((1 / T * (x + x ^ 2 / (2 * T)) : ℝ) : ℂ)
      have hderiv : ∀ x ∈ Set.uIcc (-T) 0, HasDerivAt F_neg (g_neg x) x := by
        intro x _
        have hx1 : HasDerivAt (fun t : ℝ => t + t ^ 2 / (2 * T)) (1 + 2 * x / (2 * T)) x := by
          convert (hasDerivAt_id x).fun_add ((hasDerivAt_pow 2 x).div_const (2 * T)) using 1
          norm_num
          simp
        have hx2 : HasDerivAt (fun t : ℝ => 1 / T * (t + t ^ 2 / (2 * T)))
            (1 / T * (1 + x / T)) x := by
          convert hx1.const_mul (1 / T) using 1
          field_simp [hT.ne']
        have hx3 : HasDerivAt F_neg (((1 / T * (1 + x / T) : ℝ) : ℂ)) x := hx2.ofReal_comp
        convert hx3 using 1
        simp [g_neg]
      have hint : IntervalIntegrable g_neg volume (-T) 0 := by
        have hcont : Continuous g_neg := by
          simp only [g_neg, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one]
          exact Complex.continuous_ofReal.comp
            (continuous_const.mul (continuous_const.add (continuous_id.div_const T)))
        exact hcont.intervalIntegrable (-T) 0
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
      simp only [F_neg, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one,
        Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_ofNat, Complex.ofReal_neg,
        Complex.ofReal_zero]
      field_simp [hT_ne]
      ring
    have h_pos0 : (∫ x in (0 : ℝ)..T, g_pos x) = (1 / 2 : ℂ) := by
      let F_pos : ℝ → ℂ := fun x => ((1 / T * (x - x ^ 2 / (2 * T)) : ℝ) : ℂ)
      have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) T, HasDerivAt F_pos (g_pos x) x := by
        intro x _
        have hx1 : HasDerivAt (fun t : ℝ => t - t ^ 2 / (2 * T)) (1 - 2 * x / (2 * T)) x := by
          convert (hasDerivAt_id x).fun_sub ((hasDerivAt_pow 2 x).div_const (2 * T)) using 1
          norm_num
          simp
        have hx2 : HasDerivAt (fun t : ℝ => 1 / T * (t - t ^ 2 / (2 * T)))
            (1 / T * (1 - x / T)) x := by
          convert hx1.const_mul (1 / T) using 1
          field_simp [hT.ne']
        have hx3 : HasDerivAt F_pos (((1 / T * (1 - x / T) : ℝ) : ℂ)) x := hx2.ofReal_comp
        convert hx3 using 1
        simp [g_pos]
      have hint : IntervalIntegrable g_pos volume 0 T := by
        have hcont : Continuous g_pos := by
          simp only [g_pos, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one]
          exact Complex.continuous_ofReal.comp
            (continuous_const.mul (continuous_const.sub (continuous_id.div_const T)))
        exact hcont.intervalIntegrable 0 T
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
      simp only [F_pos, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one,
        Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_ofNat, Complex.ofReal_zero]
      field_simp [hT_ne]
      ring
    rw [hsplit, hcongr_neg, hcongr_pos, h_neg0, h_pos0]
    simp [fejerKernelHat]
    norm_num
  · have hu_c : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu
    let iu : ℂ := Complex.I * (u : ℂ)
    have hiu : iu ≠ 0 := mul_ne_zero Complex.I_ne_zero hu_c
    have h_ofReal_deriv : ∀ x : ℝ, HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) x := fun x => by
      simpa using (hasDerivAt_id x).ofReal_comp
    let E : ℝ → ℂ := fun x => Complex.exp (iu * (x : ℂ))
    have hE_deriv : ∀ x : ℝ, HasDerivAt E (E x * iu) x := fun x => by
      have hx : HasDerivAt (fun t : ℝ => iu * (t : ℂ)) iu x := by
        simpa using (h_ofReal_deriv x).const_mul iu
      exact hx.cexp
    let a_pos : ℝ → ℂ := fun x => (1 / (T : ℂ)) * (1 - (x : ℂ) / (T : ℂ))
    let a_neg : ℝ → ℂ := fun x => (1 / (T : ℂ)) * (1 + (x : ℂ) / (T : ℂ))
    have ha_pos_deriv : ∀ x : ℝ, HasDerivAt a_pos (-(1 / (T : ℂ) ^ 2)) x := fun x => by
      have hx : HasDerivAt (fun t : ℝ => 1 - (t : ℂ) / (T : ℂ)) (-(1 / (T : ℂ))) x := by
        have h0 := (h_ofReal_deriv x).div_const (T : ℂ)
        simpa using (hasDerivAt_const x (1 : ℂ)).fun_sub h0
      convert hx.const_mul (1 / (T : ℂ)) using 1
      ring
    have ha_neg_deriv : ∀ x : ℝ, HasDerivAt a_neg (1 / (T : ℂ) ^ 2) x := fun x => by
      have hx : HasDerivAt (fun t : ℝ => 1 + (t : ℂ) / (T : ℂ)) (1 / (T : ℂ)) x := by
        have h0 := (h_ofReal_deriv x).div_const (T : ℂ)
        simpa using (hasDerivAt_const x (1 : ℂ)).fun_add h0
      convert hx.const_mul (1 / (T : ℂ)) using 1
      ring
    let F_pos : ℝ → ℂ := fun x => (a_pos x / iu + 1 / ((T : ℂ) ^ 2 * iu ^ 2)) * E x
    let F_neg : ℝ → ℂ := fun x => (a_neg x / iu - 1 / ((T : ℂ) ^ 2 * iu ^ 2)) * E x
    have hF_pos_deriv : ∀ x ∈ Set.uIcc (0 : ℝ) T, HasDerivAt F_pos (g_pos x) x := fun x _ => by
      have h1 : HasDerivAt (fun t : ℝ => a_pos t / iu + 1 / ((T : ℂ) ^ 2 * iu ^ 2))
          (-(1 / (T : ℂ) ^ 2) / iu) x :=
        ((ha_pos_deriv x).div_const iu).add_const _
      have hmul := h1.fun_mul (hE_deriv x)
      convert hmul using 1
      simp only [g_pos, a_pos, E, iu, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one,
        Complex.ofReal_sub]
      field_simp [hT_ne, hiu]
      ring
    have hF_neg_deriv : ∀ x ∈ Set.uIcc (-T) 0, HasDerivAt F_neg (g_neg x) x := fun x _ => by
      have h1 : HasDerivAt (fun t : ℝ => a_neg t / iu - 1 / ((T : ℂ) ^ 2 * iu ^ 2))
          ((1 / (T : ℂ) ^ 2) / iu) x :=
        ((ha_neg_deriv x).div_const iu).sub_const _
      have hmul := h1.fun_mul (hE_deriv x)
      convert hmul using 1
      simp only [g_neg, a_neg, E, iu, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one,
        Complex.ofReal_add]
      field_simp [hT_ne, hiu]
      ring
    have hint_neg' : IntervalIntegrable g_neg volume (-T) 0 := by
      have hcont : Continuous g_neg := Continuous.mul
        (Complex.continuous_ofReal.comp
          (continuous_const.mul (continuous_const.add (continuous_id.div_const T))))
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
      exact hcont.intervalIntegrable (-T) 0
    have hint_pos' : IntervalIntegrable g_pos volume 0 T := by
      have hcont : Continuous g_pos := Continuous.mul
        (Complex.continuous_ofReal.comp
          (continuous_const.mul (continuous_const.sub (continuous_id.div_const T))))
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
      exact hcont.intervalIntegrable 0 T
    rw [hsplit, hcongr_neg, hcongr_pos,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hF_neg_deriv hint_neg',
      intervalIntegral.integral_eq_sub_of_hasDerivAt hF_pos_deriv hint_pos']
    have hF_eval : (F_neg 0 - F_neg (-T)) + (F_pos T - F_pos 0) =
        (2 - E T - E (-T)) / ((T : ℂ) ^ 2 * (u : ℂ) ^ 2) := by
      have hiu_sq : iu ^ 2 = -((u : ℂ) ^ 2) := by
        dsimp [iu]; rw [mul_pow, Complex.I_sq]; ring
      have ha_pos_T : a_pos T = 0 := by simp [a_pos, div_self hT_ne]
      have ha_pos_0 : a_pos 0 = 1 / (T : ℂ) := by simp [a_pos]
      have ha_neg_0 : a_neg 0 = 1 / (T : ℂ) := by simp [a_neg]
      have ha_neg_T : a_neg (-T) = 0 := by
        dsimp [a_neg]
        rw [Complex.ofReal_neg, neg_div, div_self hT_ne]
        ring
      have hE0 : E 0 = 1 := by simp [E]
      simp only [F_neg, F_pos, ha_pos_T, ha_pos_0, ha_neg_0, ha_neg_T, hE0]
      rw [hiu_sq]
      field_simp [hT_ne, hu_c, hiu]
      ring
    rw [hF_eval]
    have hsin : (fejerKernelHat T u : ℂ) =
        (Complex.sin (((T * u / 2 : ℝ) : ℂ)) / ((T * u / 2 : ℝ) : ℂ)) ^ 2 := by
      simp [fejerKernelHat, hu]
    rw [hsin, Complex.sin]
    have hexp_pos : Complex.exp (((T * u / 2 : ℝ) : ℂ) * Complex.I) ^ 2 = E T := by
      rw [← Complex.exp_nat_mul]
      congr 1
      push_cast [iu]
      ring
    have hexp_neg : Complex.exp (-((T * u / 2 : ℝ) : ℂ) * Complex.I) ^ 2 = E (-T) := by
      rw [← Complex.exp_nat_mul]
      congr 1
      push_cast [iu]
      ring
    have hexp_prod : Complex.exp (-((T * u / 2 : ℝ) : ℂ) * Complex.I) *
        Complex.exp (((T * u / 2 : ℝ) : ℂ) * Complex.I) = 1 := by
      rw [← Complex.exp_add]
      convert Complex.exp_zero using 2
      ring
    have hnum : ((Complex.exp (-((T * u / 2 : ℝ) : ℂ) * Complex.I) -
        Complex.exp (((T * u / 2 : ℝ) : ℂ) * Complex.I)) * Complex.I / 2) ^ 2 =
        (2 - E T - E (-T)) / 4 := by
      calc
        ((Complex.exp (-((T * u / 2 : ℝ) : ℂ) * Complex.I) -
            Complex.exp (((T * u / 2 : ℝ) : ℂ) * Complex.I)) * Complex.I / 2) ^ 2
            = -((Complex.exp (-((T * u / 2 : ℝ) : ℂ) * Complex.I)) ^ 2 -
                2 * (Complex.exp (-((T * u / 2 : ℝ) : ℂ) * Complex.I) *
                  Complex.exp (((T * u / 2 : ℝ) : ℂ) * Complex.I)) +
                (Complex.exp (((T * u / 2 : ℝ) : ℂ) * Complex.I)) ^ 2) / 4 := by
              linear_combination (Complex.I_sq) *
                ((Complex.exp (-((T * u / 2 : ℝ) : ℂ) * Complex.I) -
                  Complex.exp (((T * u / 2 : ℝ) : ℂ) * Complex.I)) ^ 2 / 4)
        _ = -(E (-T) - 2 * 1 + E T) / 4 := by rw [hexp_neg, hexp_pos, hexp_prod]
        _ = (2 - E T - E (-T)) / 4 := by ring
    rw [div_pow, hnum]
    push_cast
    field_simp [hT_ne, hu_c]
    ring

section
open Classical

/-- Arithmetic Fejér–Weil Spectral Multiplicity Limit (Theorem 7.2 $(\Leftarrow)$):
Under discrete gap separation around `λ` and Riemann–von Mangoldt summability,
`∑' i, m i * fejerKernelHat T (γ i - λ)` converges as `T → ∞` to `m i₀` if `γ i₀ = λ`
and `0` otherwise. -/
theorem fejer_weil_multiplicity_limit
    {ι : Type*} (γ : ι → ℝ) (hγ : Function.Injective γ) (m : ι → ℕ) (lam : ℝ)
    (hgap : ∃ δ > 0, ∀ i, γ i ≠ lam → δ ≤ |γ i - lam|)
    (hsum : Summable (fun i => (m i : ℝ) / (1 + (γ i - lam) ^ 2))) :
    Filter.Tendsto (fun T : ℝ => ∑' i : ι, (m i : ℝ) * fejerKernelHat T (γ i - lam))
      Filter.atTop (nhds (if h : ∃ i, γ i = lam then (m h.choose : ℝ) else 0)) := by
  obtain ⟨δ, hδ_pos, hδ⟩ := hgap
  let f : ℝ → ι → ℝ := fun T i => (m i : ℝ) * fejerKernelHat T (γ i - lam)
  let g : ι → ℝ := fun i => if γ i = lam then (m i : ℝ) else 0
  let bound : ι → ℝ := fun i => 4 * (1 + δ⁻¹ ^ 2) * ((m i : ℝ) / (1 + (γ i - lam) ^ 2))
  have h_bound_sum : Summable bound := hsum.mul_left _
  have h_lim : ∀ i : ι, Tendsto (fun T => f T i) atTop (𝓝 (g i)) := by
    intro i
    by_cases hi : γ i = lam
    · simp only [f, g, hi, sub_self, fejerKernelHat_zero, mul_one, ↓reduceIte]
      exact tendsto_const_nhds
    · have hu : γ i - lam ≠ 0 := sub_ne_zero.mpr hi
      have h0 : Tendsto (fun _ : ℝ => (0 : ℝ)) atTop (𝓝 0) := tendsto_const_nhds
      have h1 : Tendsto (fun T : ℝ => (4 * (m i : ℝ) / (γ i - lam) ^ 2) * (T ^ 2)⁻¹)
          atTop (𝓝 0) := by
        have hinv : Tendsto (fun T : ℝ => (T ^ 2)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
        simpa using hinv.const_mul (4 * (m i : ℝ) / (γ i - lam) ^ 2)
      have hg_eq : g i = 0 := by simp [g, hi]
      rw [hg_eq]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h0 h1
        (Eventually.of_forall fun T => mul_nonneg (Nat.cast_nonneg _) (fejerKernelHat_nonneg _ _))
        (eventually_atTop.mpr ⟨1, fun T hT => ?_⟩)
      have hT_pos : 0 < T := by linarith
      calc
        f T i = (m i : ℝ) * fejerKernelHat T (γ i - lam) := rfl
        _ ≤ (m i : ℝ) * (4 / (T ^ 2 * (γ i - lam) ^ 2)) := by
            gcongr
            exact fejerKernelHat_decay hu hT_pos
        _ = (4 * (m i : ℝ) / (γ i - lam) ^ 2) * (T ^ 2)⁻¹ := by
            field_simp [hT_pos.ne', hu]
  have h_dom : ∀ᶠ T in atTop, ∀ i : ι, ‖f T i‖ ≤ bound i := by
    refine eventually_atTop.mpr ⟨1, fun T hT i => ?_⟩
    have hf_nn : 0 ≤ f T i := mul_nonneg (Nat.cast_nonneg _) (fejerKernelHat_nonneg _ _)
    rw [Real.norm_of_nonneg hf_nn]
    by_cases hi : γ i = lam
    · simp only [f, bound, hi, sub_self, fejerKernelHat_zero, mul_one, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, add_zero, div_one]
      have h4 : (1 : ℝ) ≤ 4 * (1 + δ⁻¹ ^ 2) := by
        have hsq : 0 ≤ δ⁻¹ ^ 2 := sq_nonneg _
        linarith
      calc
        (m i : ℝ) = 1 * (m i : ℝ) := (one_mul _).symm
        _ ≤ 4 * (1 + δ⁻¹ ^ 2) * (m i : ℝ) := by gcongr
    · have hu : γ i - lam ≠ 0 := sub_ne_zero.mpr hi
      have hT_pos : 0 < T := by linarith
      have hT_sq : 1 ≤ T ^ 2 := one_le_pow₀ hT
      have hgap_i : δ ≤ |γ i - lam| := hδ i hi
      have hsq_gap : δ ^ 2 ≤ (γ i - lam) ^ 2 := by
        simpa [sq_abs] using sq_le_sq.mpr (by rwa [abs_of_pos hδ_pos])
      have hu_sq_pos : 0 < (γ i - lam) ^ 2 := sq_pos_of_ne_zero hu
      have h1_sq_pos : 0 < 1 + (γ i - lam) ^ 2 := by positivity
      have hfrac : 1 / (γ i - lam) ^ 2 ≤ (1 + δ⁻¹ ^ 2) / (1 + (γ i - lam) ^ 2) := by
        rw [div_le_div_iff₀ hu_sq_pos h1_sq_pos]
        have hδ_mul : 1 ≤ δ⁻¹ ^ 2 * (γ i - lam) ^ 2 := by
          calc
            (1 : ℝ) = δ⁻¹ ^ 2 * δ ^ 2 := by field_simp [hδ_pos.ne']
            _ ≤ δ⁻¹ ^ 2 * (γ i - lam) ^ 2 := by gcongr
        nlinarith
      calc
        f T i = (m i : ℝ) * fejerKernelHat T (γ i - lam) := rfl
        _ ≤ (m i : ℝ) * (4 / (T ^ 2 * (γ i - lam) ^ 2)) := by
            gcongr
            exact fejerKernelHat_decay hu hT_pos
        _ ≤ (m i : ℝ) * (4 / (1 * (γ i - lam) ^ 2)) := by
            gcongr
        _ = 4 * (m i : ℝ) * (1 / (γ i - lam) ^ 2) := by ring
        _ ≤ 4 * (m i : ℝ) * ((1 + δ⁻¹ ^ 2) / (1 + (γ i - lam) ^ 2)) := by gcongr
        _ = bound i := by simp only [bound]; ring
  have htend := tendsto_tsum_of_dominated_convergence h_bound_sum h_lim h_dom
  have hsum_g : (∑' i : ι, g i) = if h : ∃ i, γ i = lam then (m h.choose : ℝ) else 0 := by
    split_ifs with h
    · let i₀ := h.choose
      have hi₀ : γ i₀ = lam := h.choose_spec
      have hg_ite : g = fun i => if i = i₀ then (m i₀ : ℝ) else 0 := by
        ext i
        by_cases hi : i = i₀
        · subst hi; simp [g, hi₀]
        · have hne : γ i ≠ lam := fun hgi => hi (hγ (hgi.trans hi₀.symm))
          simp [g, hi, hne]
      rw [hg_ite, tsum_ite_eq]
    · have hg0 : g = fun _ => (0 : ℝ) := by
        ext i
        have hne : γ i ≠ lam := fun hgi => h ⟨i, hgi⟩
        simp [g, hne]
      rw [hg0, tsum_zero]
  simpa [f, hsum_g] using htend

end

/-- Non-cancellation of the off-line Laplace pole residue in Theorem 7.2 $(\Rightarrow)$:
when `1 ≤ m₁` and `w₀ ≠ 0`, the combined residue `(m₁ + m₂) / w₀^2` cannot vanish. -/
theorem laplace_residue_non_cancellation {w₀ : ℂ} (hw₀ : w₀ ≠ 0) {m₁ m₂ : ℕ}
    (hm₁ : 1 ≤ m₁) :
    ((m₁ + m₂ : ℕ) : ℂ) / w₀ ^ 2 ≠ 0 := by
  refine div_ne_zero ?_ (pow_ne_zero 2 hw₀)
  exact Nat.cast_ne_zero.mpr (by omega)

/-! ## 4. Multiplicity-Exact Graded Arithmetic Fock–Weil Operator (Theorem 7.4 / `thm:m04-graded-fock-hp`) -/

/-- Index type for the Graded Arithmetic Fock–Weil Hilbert space without zero simplicity:
grade `r ∈ ℕ+` paired with zeros `i : ι` having multiplicity `m i ≥ r`. -/
def FockIndex {ι : Type*} (m : ι → ℕ) : Type _ :=
  Σ (r : ℕ+), {i : ι // (r : ℕ) ≤ m i}

/-- Graded Arithmetic Fock–Weil Hilbert space `⊕_{r ≥ 1} ℓ²({m ≥ r})`. -/
abbrev GradedFockSpace {ι : Type*} (m : ι → ℕ) : Type _ :=
  lp (fun _ : FockIndex m => ℂ) 2

/-- Bijection between `FockIndex m` and the multiplicity fibers `Σ i : ι, Fin (m i)`. -/
def fockIndexEquiv {ι : Type*} (m : ι → ℕ) : FockIndex m ≃ Σ i : ι, Fin (m i) where
  toFun p := ⟨p.2.1, ⟨(p.1 : ℕ) - 1, by
    have h1 := p.1.pos
    have h2 := p.2.2
    omega⟩⟩
  invFun q := ⟨⟨q.2.1 + 1, Nat.succ_pos _⟩, ⟨q.1, q.2.isLt⟩⟩
  left_inv p := by
    rcases p with ⟨⟨r, hr⟩, ⟨i, hri⟩⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
    rfl
  right_inv q := by
    rcases q with ⟨i, ⟨k, hk⟩⟩
    rfl

/-- Maximal domain of the Graded Arithmetic Fock–Weil operator `H_fock`. -/
def H_fockDomain {ι : Type*} (γ : ι → ℝ) (m : ι → ℕ) :
    Submodule ℂ (GradedFockSpace m) where
  carrier := {f : GradedFockSpace m |
    Summable (fun p : FockIndex m => ‖((γ p.2.1 : ℂ) * f p)‖ ^ 2)}
  zero_mem' := by
    change Summable (fun p : FockIndex m => ‖((γ p.2.1 : ℂ) * (0 : GradedFockSpace m) p)‖ ^ 2)
    simp
  add_mem' {f g} hf hg := by
    change Summable (fun p : FockIndex m => ‖((γ p.2.1 : ℂ) * f p)‖ ^ 2) at hf
    change Summable (fun p : FockIndex m => ‖((γ p.2.1 : ℂ) * g p)‖ ^ 2) at hg
    change Summable (fun p : FockIndex m => ‖((γ p.2.1 : ℂ) * (f + g) p)‖ ^ 2)
    have hf' : Memℓp (fun p : FockIndex m => (γ p.2.1 : ℂ) * f p) 2 := by
      apply memℓp_gen
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hf
    have hg' : Memℓp (fun p : FockIndex m => (γ p.2.1 : ℂ) * g p) 2 := by
      apply memℓp_gen
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hg
    have hmem : Memℓp (fun p : FockIndex m => (γ p.2.1 : ℂ) * (f + g) p) 2 := by
      have hadd : (fun p : FockIndex m => (γ p.2.1 : ℂ) * (f + g) p) =
          (fun p => (γ p.2.1 : ℂ) * f p) + (fun p => (γ p.2.1 : ℂ) * g p) := by
        ext p; simp [mul_add]
      rw [hadd]
      exact Memℓp.add hf' hg'
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (memℓp_gen_iff (by simp : 0 < (2 : ℝ≥0∞).toReal)).mp hmem
  smul_mem' c {f} hf := by
    change Summable (fun p : FockIndex m => ‖((γ p.2.1 : ℂ) * f p)‖ ^ 2) at hf
    change Summable (fun p : FockIndex m => ‖((γ p.2.1 : ℂ) * (c • f) p)‖ ^ 2)
    have hf' : Memℓp (fun p : FockIndex m => (γ p.2.1 : ℂ) * f p) 2 := by
      apply memℓp_gen
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hf
    have hmem : Memℓp (fun p : FockIndex m => (γ p.2.1 : ℂ) * (c • f) p) 2 := by
      have hsmul : (fun p : FockIndex m => (γ p.2.1 : ℂ) * (c • f) p) =
          c • (fun p => (γ p.2.1 : ℂ) * f p) := by
        ext p; simp [smul_eq_mul]; ring
      rw [hsmul]
      exact Memℓp.const_smul hf' c
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (memℓp_gen_iff (by simp : 0 < (2 : ℝ≥0∞).toReal)).mp hmem

/-- The Graded Arithmetic Fock–Weil Hamiltonian `H_fock` multiplying grade-`r` component at
`i` by `(γ i : ℂ)`. -/
def H_fock {ι : Type*} (γ : ι → ℝ) (m : ι → ℕ) :
    H_fockDomain γ m →ₗ[ℂ] GradedFockSpace m where
  toFun f := ⟨fun p => (γ p.2.1 : ℂ) * f.1 p, by
    apply memℓp_gen
    have hf : Summable (fun p : FockIndex m => ‖((γ p.2.1 : ℂ) * f.1 p)‖ ^ 2) := f.2
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hf⟩
  map_add' f g := by
    ext p
    change (γ p.2.1 : ℂ) * (f + g).1 p = (γ p.2.1 : ℂ) * f.1 p + (γ p.2.1 : ℂ) * g.1 p
    simp [mul_add]
  map_smul' c f := by
    ext p; simp [smul_eq_mul]; ring

@[simp]
theorem H_fock_apply {ι : Type*} (γ : ι → ℝ) (m : ι → ℕ) (f : H_fockDomain γ m)
    (p : FockIndex m) :
    H_fock γ m f p = (γ p.2.1 : ℂ) * f.1 p := rfl

/-- Symmetry of `H_fock` on its Hilbert-space domain: `⟪H_fock u, v⟫_ℂ = ⟪u, H_fock v⟫_ℂ`. -/
theorem H_fock_symmetric {ι : Type*} (γ : ι → ℝ) (m : ι → ℕ) (u v : H_fockDomain γ m) :
    ⟪H_fock γ m u, (v : GradedFockSpace m)⟫_ℂ = ⟪(u : GradedFockSpace m), H_fock γ m v⟫_ℂ := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun p => ?_
  rw [H_fock_apply, H_fock_apply, ← smul_eq_mul, ← smul_eq_mul, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal]

/-- Absence of nilpotent Jordan blocks: for all `k ≥ 1`, the iterated kernel equation
`(γ_p - λ)^k * f p = 0` is equivalent to `(γ_p - λ) * f p = 0`. -/
theorem H_fock_no_nilpotent_blocks {ι : Type*} (γ : ι → ℝ) (m : ι → ℕ)
    (lam : ℝ) (k : ℕ) (hk : 1 ≤ k) (f : GradedFockSpace m) :
    (∀ p : FockIndex m, ((γ p.2.1 : ℂ) - (lam : ℂ)) ^ k * f p = 0) ↔
      (∀ p : FockIndex m, ((γ p.2.1 : ℂ) - (lam : ℂ)) * f p = 0) := by
  have hk_ne : k ≠ 0 := by omega
  refine forall_congr' fun p => ?_
  simp only [mul_eq_zero, pow_eq_zero_iff hk_ne]

/-- Hilbert–Schmidt resolvent criterion for `H_fock`: Riemann–von Mangoldt summability
`∑' i, m i / (1 + (γ i)^2) < ∞` implies `∑' p, 1 / (1 + (γ p.2.1)^2) < ∞`. -/
theorem H_fock_hilbert_schmidt_resolvent {ι : Type*} (γ : ι → ℝ) (m : ι → ℕ)
    (hsum : Summable (fun i => (m i : ℝ) / (1 + (γ i) ^ 2))) :
    Summable (fun p : FockIndex m => 1 / (1 + (γ p.2.1) ^ 2)) := by
  rw [← (fockIndexEquiv m).symm.summable_iff]
  change Summable (fun q : Σ i : ι, Fin (m i) => 1 / (1 + (γ q.1) ^ 2))
  refine (summable_sigma_of_nonneg (fun q => by positivity)).2 ⟨?_, ?_⟩
  · intro i
    exact ⟨Finset.univ.sum _, hasSum_fintype _⟩
  · convert hsum using 1
    ext i
    rw [tsum_fintype]
    dsimp only
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    ring

/-- Eigenspace of `H_fock` at ordinate `γ i₀` (vectors supported on `{p | p.2.1 = i₀}`). -/
def Eigenspace_H_fock {ι : Type*} (m : ι → ℕ) (i₀ : ι) :
    Submodule ℂ (GradedFockSpace m) where
  carrier := {f : GradedFockSpace m | ∀ p : FockIndex m, p.2.1 ≠ i₀ → f p = 0}
  zero_mem' _ _ := by simp
  add_mem' {f g} hf hg p hp := by
    simp [hf p hp, hg p hp]
  smul_mem' c {f} hf p hp := by
    simp [hf p hp]

theorem mem_Eigenspace_H_fock_iff_eigenvalue {ι : Type*} {γ : ι → ℝ}
    (hγ : Function.Injective γ) (m : ι → ℕ) (i₀ : ι) (f : GradedFockSpace m) :
    f ∈ Eigenspace_H_fock m i₀ ↔
      ∀ p : FockIndex m, (γ p.2.1 : ℂ) * f p = (γ i₀ : ℂ) * f p := by
  constructor
  · intro hf p
    by_cases hp : p.2.1 = i₀
    · rw [hp]
    · simp [hf p hp]
  · intro hf p hp
    have hmul : ((γ p.2.1 : ℂ) - (γ i₀ : ℂ)) * f p = 0 := by
      have := hf p; linear_combination this
    have hdiff : (γ p.2.1 : ℂ) - (γ i₀ : ℂ) ≠ 0 := by
      intro h0
      apply hp
      exact hγ (Complex.ofReal_injective (sub_eq_zero.mp h0))
    exact (mul_eq_zero.mp hmul).resolve_left hdiff

section
open Classical

/-- Coordinatewise slice embedding of `v : Fin (m i₀) → ℂ` onto the `i₀`-fiber of `FockIndex m`. -/
def fockSlice {ι : Type*} (m : ι → ℕ) (i₀ : ι) (v : Fin (m i₀) → ℂ) (p : FockIndex m) : ℂ :=
  if hp : p.2.1 = i₀ then
    v ⟨(p.1 : ℕ) - 1, by
      have h1 := p.1.pos
      have h2 := p.2.2
      rw [hp] at h2
      omega⟩
  else 0

theorem memℓp_fockSlice {ι : Type*} (m : ι → ℕ) (i₀ : ι) (v : Fin (m i₀) → ℂ) :
    Memℓp (fockSlice m i₀ v) 2 := by
  apply memℓp_gen
  let s : Finset (FockIndex m) :=
    Finset.univ.image (fun k : Fin (m i₀) => (⟨⟨k.1 + 1, Nat.succ_pos _⟩, ⟨i₀, k.2⟩⟩ : FockIndex m))
  refine summable_of_ne_finset_zero (s := s) fun p hp => ?_
  have hp_ne : p.2.1 ≠ i₀ := by
    intro heq
    apply hp
    refine Finset.mem_image.mpr ⟨⟨(p.1 : ℕ) - 1, by
      have h1 := p.1.pos
      have h2 := p.2.2
      rw [heq] at h2
      omega⟩, Finset.mem_univ _, ?_⟩
    rcases p with ⟨⟨r, hr⟩, ⟨i, hri⟩⟩
    dsimp at heq
    subst heq
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
    rfl
  simp [fockSlice, hp_ne]

/-- Linear equivalence between `Eigenspace_H_fock m i₀` and `Fin (m i₀) → ℂ`, showing that
grade levels `1 ≤ r ≤ m i₀` provide `m i₀` orthogonal eigendirections. -/
def Eigenspace_H_fock_equiv {ι : Type*} (m : ι → ℕ) (i₀ : ι) :
    Eigenspace_H_fock m i₀ ≃ₗ[ℂ] (Fin (m i₀) → ℂ) where
  toFun f k := f.1 ⟨⟨k.1 + 1, Nat.succ_pos _⟩, ⟨i₀, k.2⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v := ⟨⟨fockSlice m i₀ v, memℓp_fockSlice m i₀ v⟩, fun p hp => by
    simp [fockSlice, hp]⟩
  left_inv f := by
    ext p
    change fockSlice m i₀ (fun k => f.1 ⟨⟨k.1 + 1, Nat.succ_pos _⟩, ⟨i₀, k.2⟩⟩) p = f.1 p
    by_cases hp : p.2.1 = i₀
    · simp only [fockSlice, hp, ↓reduceDIte]
      rcases p with ⟨⟨r, hr⟩, ⟨i, hri⟩⟩
      dsimp at hp
      subst hp
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
      rfl
    · simp [fockSlice, hp, f.2 p hp]
  right_inv v := by
    ext k
    change fockSlice m i₀ v ⟨⟨k.1 + 1, Nat.succ_pos _⟩, ⟨i₀, k.2⟩⟩ = v k
    simp [fockSlice]

end

/-- Exact geometric multiplicity theorem for `H_fock` (Theorem 7.4(2)):
`Module.finrank ℂ (Eigenspace_H_fock m i₀) = m i₀`. -/
theorem H_fock_exact_multiplicity {ι : Type*} (m : ι → ℕ) (i₀ : ι) :
    Module.finrank ℂ (Eigenspace_H_fock m i₀) = m i₀ := by
  rw [(Eigenspace_H_fock_equiv m i₀).finrank_eq, Module.finrank_fin_fun]

/-- Exact Hilbert–Pólya trace formula for `H_fock` (Theorem 7.4(3)):
for any test multiplier `φ : ℝ → ℂ` with `∑' i, m i * ‖φ (γ i)‖ < ∞`,
`φ (γ p.2.1)` is summable over `FockIndex m` and its trace equals `∑' i, m i * φ (γ i)`. -/
theorem H_fock_exact_trace_formula {ι : Type*} (γ : ι → ℝ) (m : ι → ℕ) (φ : ℝ → ℂ)
    (hsum : Summable (fun i => (m i : ℝ) * ‖φ (γ i)‖)) :
    Summable (fun p : FockIndex m => φ (γ p.2.1)) ∧
      ∑' p : FockIndex m, φ (γ p.2.1) = ∑' i : ι, (m i : ℂ) * φ (γ i) := by
  have hsig_norm : Summable (fun q : Σ i : ι, Fin (m i) => ‖φ (γ q.1)‖) := by
    refine (summable_sigma_of_nonneg (fun _ => norm_nonneg _)).2 ⟨?_, ?_⟩
    · intro i
      exact ⟨Finset.univ.sum _, hasSum_fintype _⟩
    · convert hsum using 1
      ext i
      rw [tsum_fintype]
      dsimp only
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hsig : Summable (fun q : Σ i : ι, Fin (m i) => φ (γ q.1)) := hsig_norm.of_norm
  refine ⟨(fockIndexEquiv m).symm.summable_iff.mp hsig, ?_⟩
  rw [← (fockIndexEquiv m).symm.tsum_eq]
  change ∑' q : Σ i : ι, Fin (m i), φ (γ q.1) = ∑' i : ι, (m i : ℂ) * φ (γ i)
  rw [hsig.tsum_sigma]
  refine tsum_congr fun i => ?_
  rw [tsum_fintype]
  dsimp only
  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]

end HilbertPolyaAlpoge

end
