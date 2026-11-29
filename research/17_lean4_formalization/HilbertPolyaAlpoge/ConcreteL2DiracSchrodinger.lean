module

public import HilbertPolyaAlpoge.CoreDefs
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

/-!
# Concrete Standard-`L²` Dirac & Supersymmetric Witten–Schrödinger Hamiltonians

Formalizes Section 2 / HP-I (`16_concrete_l2_dirac_schrodinger/section_concrete_l2_hamiltonians.tex`):
1. `SL_2(ℝ)` Iwasawa factor `iwasawaR`, inverse `iwasawaRInv`, unimodular metric `unimodularM`,
   intermediate potential `potentialV0`, `SO(2)` Kulish–Sklyanin gauge rotation `so2Rot`,
   traceless symmetric Dirac potential `diracPotentialV`, pointwise norm isometry,
   boundary condition preservation, exact Dirac-to-canonical ODE equivalence, and
   constancy of the symplectic Wronskian (Theorem 2.1).
2. Exact Witten supersymmetry `D_w²` factorization into partner Schrödinger channels
   `w² ± w'`, Pauli anticommutation, and chiral-breaking mass vanishing for real characters
   (Corollary 2.2).
3. Causal prime light-cone locality for the KGL equation on `[0, r]`, finite-`s` soliton
   `2 / (s - s_c)²` wall blow-up, and Rallis–Theta coercivity shield (Theorems 2.3 & 2.4).
4. Exact closed-form confining `16 π² q⁻² exp(4s)` WKB `T log T` phase-space action
   (Proposition 2.5).
-/

noncomputable section

open Complex Matrix MeasureTheory

namespace HilbertPolyaAlpoge

/-! ## 1. `SL_2(ℝ)` Iwasawa + `SO(2)` Kulish–Sklyanin Gauge Transformation -/

/-- Upper-triangular `SL_2(ℝ)` Iwasawa factor `R(a, b)`. -/
def iwasawaR (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![a, b / a; 0, 1 / a]

/-- Explicit inverse `R(a, b)⁻¹` of the Iwasawa factor for `a ≠ 0`. -/
def iwasawaRInv (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1 / a, -b / a; 0, a]

/-- Derivative matrix `R'(s)` along differentiable paths `(a(s), b(s))`. -/
def iwasawaRDeriv (a a' b b' : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![a', (b' * a - b * a') / a ^ 2; 0, -a' / a ^ 2]

/-- Unimodular real symmetric metric `M̃(a, b) = R(a, b)ᵀ * R(a, b)`. -/
def unimodularM (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![a ^ 2, b; b, (1 + b ^ 2) / a ^ 2]

/-- Intermediate gauge potential `V_0 = J * R' * R⁻¹`. -/
def potentialV0 (a a' b b' : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, a' / a; a' / a, b' - 2 * b * a' / a]

/-- `SO(2)` Kulish–Sklyanin gauge rotation `exp(θ J) = cos θ • I + sin θ • J₂`. -/
def so2Rot (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Real.cos θ • (1 : Matrix (Fin 2) (Fin 2) ℝ) + Real.sin θ • J₂

/-- First component `v₁` (chiral-breaking Dirac mass `σ_z` coefficient) of `V_χ`. -/
def diracV1 (a a' b b' θ : ℝ) : ℝ :=
  let θ' := (b' - 2 * b * a' / a) / 2;
  (-θ') * Real.cos (2 * θ) - (a' / a) * Real.sin (2 * θ)

/-- Second component `v₂` (Witten superpotential `σ_x` coefficient) of `V_χ`. -/
def diracV2 (a a' b b' θ : ℝ) : ℝ :=
  let θ' := (b' - 2 * b * a' / a) / 2;
  (-θ') * Real.sin (2 * θ) + (a' / a) * Real.cos (2 * θ)

/-- Traceless symmetric standard-`L²` Dirac potential `V_χ = v₁ σ_z + v₂ σ_x`. -/
def diracPotentialV (a a' b b' θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let θ' := (b' - 2 * b * a' / a) / 2;
  let v₁ := -θ' * Real.cos (2 * θ) - (a' / a) * Real.sin (2 * θ);
  let v₂ := -θ' * Real.sin (2 * θ) + (a' / a) * Real.cos (2 * θ);
  v₁ • σz + v₂ • σx

theorem iwasawaR_det {a b : ℝ} (ha : a ≠ 0) : Matrix.det (iwasawaR a b) = 1 := by
  simp [iwasawaR, Matrix.det_fin_two]
  field_simp

theorem iwasawaR_mul_inv {a b : ℝ} (ha : a ≠ 0) :
    iwasawaR a b * iwasawaRInv a b = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [iwasawaR, iwasawaRInv, Matrix.mul_apply, Fin.sum_univ_two]
  · exact mul_inv_cancel₀ ha
  · field_simp; ring
  · exact inv_mul_cancel₀ ha

theorem iwasawaR_inv_mul {a b : ℝ} (ha : a ≠ 0) :
    iwasawaRInv a b * iwasawaR a b = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [iwasawaR, iwasawaRInv, Matrix.mul_apply, Fin.sum_univ_two]
  · exact inv_mul_cancel₀ ha
  · field_simp; ring
  · exact mul_inv_cancel₀ ha

theorem iwasawaR_transpose_mul {a b : ℝ} (ha : a ≠ 0) :
    (iwasawaR a b)ᵀ * iwasawaR a b = unimodularM a b := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [iwasawaR, unimodularM, Matrix.mul_apply, Fin.sum_univ_two]
  · ring
  · field_simp
  · field_simp
  · field_simp; ring

theorem unimodularM_det {a b : ℝ} (ha : a ≠ 0) : Matrix.det (unimodularM a b) = 1 := by
  simp [unimodularM, Matrix.det_fin_two]
  field_simp
  ring

theorem iwasawaR_symplectic {a b : ℝ} (ha : a ≠ 0) :
    iwasawaR a b * J₂ * (iwasawaR a b)ᵀ = J₂ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [iwasawaR, J₂, Matrix.mul_apply, Fin.sum_univ_two]
  · ring
  · field_simp
  · field_simp

theorem iwasawaRInv_symplectic {a b : ℝ} (ha : a ≠ 0) :
    (iwasawaRInv a b)ᵀ * J₂ * iwasawaRInv a b = J₂ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [iwasawaRInv, J₂, Matrix.mul_apply, Fin.sum_univ_two]
  · field_simp
  · field_simp
  · ring

theorem iwasawaR_transpose_symplectic {a b : ℝ} (ha : a ≠ 0) :
    (iwasawaR a b)ᵀ * J₂ * iwasawaR a b = J₂ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [iwasawaR, J₂, Matrix.mul_apply, Fin.sum_univ_two]
  · field_simp
  · field_simp
  · field_simp; ring

theorem so2Rot_transpose (θ : ℝ) : (so2Rot θ)ᵀ = so2Rot (-θ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [so2Rot, J₂, Real.cos_neg, Real.sin_neg]

theorem so2Rot_orthogonal (θ : ℝ) : (so2Rot θ)ᵀ * so2Rot θ = 1 := by
  have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [so2Rot, J₂, Matrix.mul_apply, Fin.sum_univ_two] <;>
    linarith

theorem so2Rot_mul_transpose (θ : ℝ) : so2Rot θ * (so2Rot θ)ᵀ = 1 := by
  have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [so2Rot, J₂, Matrix.mul_apply, Fin.sum_univ_two] <;>
    linarith

theorem so2Rot_mul_neg (θ : ℝ) : so2Rot θ * so2Rot (-θ) = 1 := by
  rw [← so2Rot_transpose]
  exact so2Rot_mul_transpose θ

theorem so2Rot_comm_J₂ (θ : ℝ) : so2Rot θ * J₂ = J₂ * so2Rot θ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [so2Rot, J₂, Matrix.mul_apply, Fin.sum_univ_two]

theorem potentialV0_eq_J_Rderiv_Rinv {a a' b b' : ℝ} (ha : a ≠ 0) :
    J₂ * !![a', (b' * a - b * a') / a ^ 2; 0, -a' / a ^ 2] * iwasawaRInv a b =
      potentialV0 a a' b b' := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [J₂, iwasawaRInv, potentialV0, Matrix.mul_apply, Fin.sum_univ_two]
  · field_simp
  · field_simp
  · field_simp; ring

theorem potentialV0_symm (a a' b b' : ℝ) :
    (potentialV0 a a' b b')ᵀ = potentialV0 a a' b b' := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [potentialV0]

theorem potentialV0_trace (a a' b b' : ℝ) :
    Matrix.trace (potentialV0 a a' b b') = b' - 2 * b * a' / a := by
  simp [potentialV0, Matrix.trace, Fin.sum_univ_two]

theorem diracPotentialV_symm (a a' b b' θ : ℝ) :
    (diracPotentialV a a' b b' θ)ᵀ = diracPotentialV a a' b b' θ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diracPotentialV, σz, σx]

theorem diracPotentialV_trace (a a' b b' θ : ℝ) :
    Matrix.trace (diracPotentialV a a' b b' θ) = 0 := by
  simp [diracPotentialV, Matrix.trace, Fin.sum_univ_two, σz, σx]
  ring

theorem so2Rot_conj_σz (θ : ℝ) :
    so2Rot θ * σz * so2Rot (-θ) = Real.cos (2 * θ) • σz + Real.sin (2 * θ) • σx := by
  have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  have hs : Real.sin θ * Real.sin θ = 1 - Real.cos θ ^ 2 := by nlinarith
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [so2Rot, σz, σx, J₂, Matrix.mul_apply, Fin.sum_univ_two,
      Real.cos_two_mul, Real.sin_two_mul]
  · rw [hs]; ring
  · ring
  · ring
  · rw [hs]; ring

theorem so2Rot_conj_σx (θ : ℝ) :
    so2Rot θ * σx * so2Rot (-θ) = -Real.sin (2 * θ) • σz + Real.cos (2 * θ) • σx := by
  have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  have hs : Real.sin θ * Real.sin θ = 1 - Real.cos θ ^ 2 := by nlinarith
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [so2Rot, σz, σx, J₂, Matrix.mul_apply, Fin.sum_univ_two,
      Real.cos_two_mul, Real.sin_two_mul]
  · ring
  · rw [hs]; ring
  · rw [hs]; ring
  · ring

theorem diracPotentialV_eq_gauge_conjugate (a a' b b' θ : ℝ) :
    diracPotentialV a a' b b' θ =
      so2Rot θ * (potentialV0 a a' b b' - ((b' - 2 * b * a' / a) / 2) • 1) * so2Rot (-θ) := by
  have hV0 :
      potentialV0 a a' b b' - ((b' - 2 * b * a' / a) / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) =
        (-((b' - 2 * b * a' / a) / 2)) • σz + (a' / a) • σx := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [potentialV0, σz, σx]; all_goals ring
  rw [hV0, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.smul_mul, so2Rot_conj_σz, so2Rot_conj_σx]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diracPotentialV, σz, σx]; all_goals ring

private theorem complex_norm_sq_eq (z : ℂ) :
    ((‖z‖ ^ 2 : ℝ) : ℂ) = starRingEnd ℂ z * z := by
  simpa using (RCLike.conj_mul z).symm

private theorem sum_norm_sq_mulVec_ofReal (G : Matrix (Fin 2) (Fin 2) ℝ) (y : Fin 2 → ℂ) :
    ((∑ i : Fin 2, ‖(G.map ((↑) : ℝ → ℂ) *ᵥ y) i‖ ^ 2 : ℝ) : ℂ) =
      ∑ i : Fin 2, ∑ j : Fin 2, starRingEnd ℂ (y i) * ((Gᵀ * G) i j : ℂ) * y j := by
  simp only [Fin.sum_univ_two, Complex.ofReal_add, complex_norm_sq_eq]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply,
    map_add, map_mul, Complex.conj_ofReal, Matrix.mul_apply, Matrix.transpose_apply]
  push_cast
  ring

theorem pointwise_norm_isometry {a b θ : ℝ} (ha : a ≠ 0) (y : Fin 2 → ℂ) :
    ((∑ i : Fin 2,
        ‖((so2Rot θ * iwasawaR a b).map ((↑) : ℝ → ℂ) *ᵥ y) i‖ ^ 2 : ℝ) : ℂ) =
      ∑ i : Fin 2, ∑ j : Fin 2, starRingEnd ℂ (y i) * (unimodularM a b i j : ℂ) * y j := by
  have hGtG : (so2Rot θ * iwasawaR a b)ᵀ * (so2Rot θ * iwasawaR a b) = unimodularM a b := by
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (so2Rot θ)ᵀ (so2Rot θ),
      so2Rot_orthogonal, Matrix.one_mul, iwasawaR_transpose_mul ha]
  rw [sum_norm_sq_mulVec_ofReal, hGtG]

theorem pointwise_l2_norm_isometry {a b θ : ℝ} (ha : a ≠ 0) (y : Fin 2 → ℂ) :
    ((‖(EuclideanSpace.equiv (Fin 2) ℂ).symm
        ((so2Rot θ * iwasawaR a b).map ((↑) : ℝ → ℂ) *ᵥ y)‖ ^ 2 : ℝ) : ℂ) =
      ∑ i : Fin 2, ∑ j : Fin 2, starRingEnd ℂ (y i) * (unimodularM a b i j : ℂ) * y j := by
  rw [PiLp.norm_sq_eq_of_L2]
  exact pointwise_norm_isometry ha y

theorem initial_boundary_preserved {a b : ℝ} (ha : a ≠ 0) (y : Fin 2 → ℝ) :
    ((so2Rot 0 * iwasawaR a b) *ᵥ y) 1 = 0 ↔ y 1 = 0 := by
  have h0 : so2Rot 0 = 1 := by
    simp [so2Rot]
  rw [h0, Matrix.one_mul]
  simp [iwasawaR, Matrix.mulVec, dotProduct, Fin.sum_univ_two, inv_ne_zero ha]

theorem initial_boundary_preserved_complex {a b : ℝ} (ha : a ≠ 0) (y : Fin 2 → ℂ) :
    ((so2Rot 0 * iwasawaR a b).map ((↑) : ℝ → ℂ) *ᵥ y) 1 = 0 ↔ y 1 = 0 := by
  have h0 : so2Rot 0 = 1 := by
    simp [so2Rot]
  rw [h0, Matrix.one_mul]
  simp [iwasawaR, Matrix.mulVec, dotProduct, Fin.sum_univ_two, ha]

private theorem hasDerivAt_so2Rot_entry {θ : ℝ → ℝ} {θ' s : ℝ}
    (hθ : HasDerivAt θ θ' s) (i j : Fin 2) :
    HasDerivAt (fun t => so2Rot (θ t) i j) ((θ' • (J₂ * so2Rot (θ s))) i j) s := by
  have hcos : HasDerivAt (fun t => Real.cos (θ t)) (-Real.sin (θ s) * θ') s :=
    (Real.hasDerivAt_cos (θ s)).comp s hθ
  have hsin : HasDerivAt (fun t => Real.sin (θ t)) (Real.cos (θ s) * θ') s :=
    (Real.hasDerivAt_sin (θ s)).comp s hθ
  have hJ : J₂ * so2Rot (θ s) =
      !![-Real.sin (θ s), -Real.cos (θ s); Real.cos (θ s), -Real.sin (θ s)] := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [J₂, so2Rot, Matrix.mul_apply, Fin.sum_univ_two]
  rw [hJ]
  fin_cases i <;> fin_cases j <;>
    simp [so2Rot, J₂, Matrix.smul_apply, smul_eq_mul]
  · convert hcos using 1; ring
  · convert hsin.neg using 1; ring
  · convert hsin using 1; ring
  · convert hcos using 1; ring

private theorem hasDerivAt_iwasawaR_entry {a b : ℝ → ℝ} {a' b' s : ℝ}
    (ha0 : a s ≠ 0) (ha : HasDerivAt a a' s) (hb : HasDerivAt b b' s) (i j : Fin 2) :
    HasDerivAt (fun t => iwasawaR (a t) (b t) i j)
      (iwasawaRDeriv (a s) a' (b s) b' i j) s := by
  fin_cases i <;> fin_cases j <;> simp [iwasawaR, iwasawaRDeriv]
  · exact ha
  · exact hb.div ha ha0
  · exact hasDerivAt_const s 0
  · convert ha.inv ha0 using 1

private theorem hasDerivAt_matrix_mul_entry {A B : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {A' B' : Matrix (Fin 2) (Fin 2) ℝ} {s : ℝ}
    (hA : ∀ i j, HasDerivAt (fun t => A t i j) (A' i j) s)
    (hB : ∀ i j, HasDerivAt (fun t => B t i j) (B' i j) s) (i j : Fin 2) :
    HasDerivAt (fun t => (A t * B t) i j) ((A' * B s + A s * B') i j) s := by
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.add_apply]
  have h0 := (hA i 0).mul (hB 0 j)
  have h1 := (hA i 1).mul (hB 1 j)
  convert h0.add h1 using 1
  ring

private theorem hasDerivAt_matrix_ofReal_mulVec {G : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {y : ℝ → Fin 2 → ℂ} {G' : Matrix (Fin 2) (Fin 2) ℝ} {y' : Fin 2 → ℂ} {s : ℝ}
    (hG : ∀ i j, HasDerivAt (fun t => G t i j) (G' i j) s)
    (hy : HasDerivAt y y' s) :
    HasDerivAt (fun t => (G t).map ((↑) : ℝ → ℂ) *ᵥ y t)
      (G'.map ((↑) : ℝ → ℂ) *ᵥ y s + (G s).map ((↑) : ℝ → ℂ) *ᵥ y') s := by
  rw [hasDerivAt_pi]
  intro i
  have hy0 : HasDerivAt (fun t => y t 0) (y' 0) s := (hasDerivAt_pi.mp hy) 0
  have hy1 : HasDerivAt (fun t => y t 1) (y' 1) s := (hasDerivAt_pi.mp hy) 1
  have hg0 : HasDerivAt (fun t => (G t i 0 : ℂ)) (G' i 0 : ℂ) s := (hG i 0).ofReal_comp
  have hg1 : HasDerivAt (fun t => (G t i 1 : ℂ)) (G' i 1 : ℂ) s := (hG i 1).ofReal_comp
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.add_apply, Matrix.map_apply]
  convert (hg0.mul hy0).add (hg1.mul hy1) using 1
  ring

private theorem matrix_map_ofReal_mul (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    (A * B).map ((↑) : ℝ → ℂ) = A.map ((↑) : ℝ → ℂ) * B.map ((↑) : ℝ → ℂ) := by
  ext i j
  simp [Matrix.mul_apply, Fin.sum_univ_two]

private theorem matrix_map_ofReal_add (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    (A + B).map ((↑) : ℝ → ℂ) = A.map ((↑) : ℝ → ℂ) + B.map ((↑) : ℝ → ℂ) := by
  ext i j
  simp

private theorem matrix_map_ofReal_neg (A : Matrix (Fin 2) (Fin 2) ℝ) :
    (-A).map ((↑) : ℝ → ℂ) = -(A.map ((↑) : ℝ → ℂ)) := by
  ext i j
  simp

theorem dirac_ode_iff_canonical_ode
    {a b θ : ℝ → ℝ} {y : ℝ → Fin 2 → ℂ} {s a' b' θ' : ℝ} {y' : Fin 2 → ℂ} {z : ℂ}
    (ha0 : a s ≠ 0) (ha : HasDerivAt a a' s) (hb : HasDerivAt b b' s)
    (hθ : HasDerivAt θ θ' s) (hθ' : θ' = (b' - 2 * b s * a' / a s) / 2)
    (hy : HasDerivAt y y' s) :
    let Ψ : ℝ → Fin 2 → ℂ := fun t =>
      (so2Rot (θ t) * iwasawaR (a t) (b t)).map ((↑) : ℝ → ℂ) *ᵥ y t
    ∃ Ψ' : Fin 2 → ℂ, HasDerivAt Ψ Ψ' s ∧
      (J₂ℂ *ᵥ y' = (-z) • (unimodularM (a s) (b s)).map ((↑) : ℝ → ℂ) *ᵥ y s ↔
        -(J₂ℂ *ᵥ Ψ') +
            (diracPotentialV (a s) a' (b s) b' (θ s)).map ((↑) : ℝ → ℂ) *ᵥ Ψ s =
          z • Ψ s) := by
  intro Ψ
  let Q : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t => so2Rot (θ t)
  let R : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t => iwasawaR (a t) (b t)
  let G : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t => Q t * R t
  let Q' : Matrix (Fin 2) (Fin 2) ℝ := θ' • (J₂ * Q s)
  let R' : Matrix (Fin 2) (Fin 2) ℝ := iwasawaRDeriv (a s) a' (b s) b'
  let G' : Matrix (Fin 2) (Fin 2) ℝ := Q' * R s + Q s * R'
  let Ψ' : Fin 2 → ℂ := G'.map ((↑) : ℝ → ℂ) *ᵥ y s + (G s).map ((↑) : ℝ → ℂ) *ᵥ y'
  have hG : ∀ i j, HasDerivAt (fun t => G t i j) (G' i j) s :=
    hasDerivAt_matrix_mul_entry (hasDerivAt_so2Rot_entry hθ) (hasDerivAt_iwasawaR_entry ha0 ha hb)
  have hΨ : HasDerivAt Ψ Ψ' s := hasDerivAt_matrix_ofReal_mulVec hG hy
  refine ⟨Ψ', hΨ, ?_⟩
  let V : Matrix (Fin 2) (Fin 2) ℝ := diracPotentialV (a s) a' (b s) b' (θ s)
  have hVR : -J₂ * G' + V * G s = 0 := by
    have hV_eq : V = Q s * (potentialV0 (a s) a' (b s) b' - θ' • 1) * so2Rot (-(θ s)) := by
      rw [hθ']
      exact diracPotentialV_eq_gauge_conjugate (a s) a' (b s) b' (θ s)
    have hQinv : so2Rot (-(θ s)) * Q s = 1 := by
      dsimp [Q]
      rw [← so2Rot_transpose]
      exact so2Rot_orthogonal (θ s)
    have hV0_eq : potentialV0 (a s) a' (b s) b' = J₂ * R' * iwasawaRInv (a s) (b s) :=
      (potentialV0_eq_J_Rderiv_Rinv ha0).symm
    have hRinv : iwasawaRInv (a s) (b s) * R s = 1 := iwasawaR_inv_mul ha0
    have hJ2Q : J₂ * Q s = Q s * J₂ := (so2Rot_comm_J₂ (θ s)).symm
    have h1 : -J₂ * (Q' * R s) = θ' • (Q s * R s) := by
      dsimp [Q']
      rw [Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_smul,
        ← Matrix.mul_assoc J₂ (J₂ * Q s) (R s), ← Matrix.mul_assoc J₂ J₂ (Q s),
        J₂_sq, Matrix.neg_mul, Matrix.one_mul, Matrix.neg_mul, smul_neg, neg_neg]
    have h2 : -J₂ * (Q s * R') = -(Q s * (J₂ * R')) := by
      rw [Matrix.neg_mul, ← Matrix.mul_assoc J₂ (Q s) R', hJ2Q, Matrix.mul_assoc]
    have h3 : V * G s = Q s * (J₂ * R') - θ' • (Q s * R s) := by
      dsimp [G]
      rw [hV_eq,
        Matrix.mul_assoc (Q s * (potentialV0 (a s) a' (b s) b' - θ' • 1))
          (so2Rot (-(θ s))) (Q s * R s),
        ← Matrix.mul_assoc (so2Rot (-(θ s))) (Q s) (R s), hQinv, Matrix.one_mul,
        Matrix.mul_assoc (Q s) (potentialV0 (a s) a' (b s) b' - θ' • 1) (R s),
        Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_smul,
        hV0_eq, Matrix.mul_assoc (J₂ * R') (iwasawaRInv (a s) (b s)) (R s),
        hRinv, Matrix.mul_one]
    dsimp [G']
    rw [Matrix.mul_add, h1, h2, h3]
    abel
  have hJ2ℂ : J₂ℂ = J₂.map ((↑) : ℝ → ℂ) := rfl
  have hLHS :
      -(J₂ℂ *ᵥ Ψ') + V.map ((↑) : ℝ → ℂ) *ᵥ Ψ s = -((J₂ * G s).map ((↑) : ℝ → ℂ) *ᵥ y') := by
    have hmap : ((-J₂ * G' + V * G s).map ((↑) : ℝ → ℂ)) = 0 := by
      rw [hVR]
      ext i j
      simp
    have hexpand :
        -(J₂ℂ *ᵥ Ψ') + V.map ((↑) : ℝ → ℂ) *ᵥ Ψ s =
          (-J₂ * G' + V * G s).map ((↑) : ℝ → ℂ) *ᵥ y s -
            (J₂ * G s).map ((↑) : ℝ → ℂ) *ᵥ y' := by
      rw [show Ψ' = G'.map ((↑) : ℝ → ℂ) *ᵥ y s + (G s).map ((↑) : ℝ → ℂ) *ᵥ y' from rfl,
        show Ψ s = (G s).map ((↑) : ℝ → ℂ) *ᵥ y s from rfl, hJ2ℂ,
        Matrix.mulVec_add, neg_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        Matrix.mulVec_mulVec, ← matrix_map_ofReal_mul, ← matrix_map_ofReal_mul,
        ← matrix_map_ofReal_mul, Matrix.neg_mul, matrix_map_ofReal_add, matrix_map_ofReal_neg,
        Matrix.add_mulVec, Matrix.neg_mulVec, sub_eq_add_neg]
      abel
    rw [hexpand, hmap, Matrix.zero_mulVec, zero_sub]
  rw [hLHS]
  let M : Matrix (Fin 2) (Fin 2) ℝ := unimodularM (a s) (b s)
  have hGtG : (G s)ᵀ * G s = M := by
    dsimp [G, Q, R, M]
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (so2Rot (θ s))ᵀ (so2Rot (θ s)),
      so2Rot_orthogonal, Matrix.one_mul, iwasawaR_transpose_mul ha0]
  have hGtJG : (G s)ᵀ * (J₂ * G s) = J₂ := by
    dsimp [G, Q, R]
    calc
      (so2Rot (θ s) * iwasawaR (a s) (b s))ᵀ * (J₂ * (so2Rot (θ s) * iwasawaR (a s) (b s)))
          = (iwasawaR (a s) (b s))ᵀ * ((so2Rot (θ s))ᵀ * (J₂ * so2Rot (θ s))) *
              iwasawaR (a s) (b s) := by
              rw [Matrix.transpose_mul]
              simp only [Matrix.mul_assoc]
      _ = (iwasawaR (a s) (b s))ᵀ * J₂ * iwasawaR (a s) (b s) := by
            rw [← so2Rot_comm_J₂ (θ s), ← Matrix.mul_assoc (so2Rot (θ s))ᵀ (so2Rot (θ s)) J₂,
              so2Rot_orthogonal, Matrix.one_mul]
      _ = J₂ := iwasawaR_transpose_symplectic ha0
  let GInv : Matrix (Fin 2) (Fin 2) ℝ := iwasawaRInv (a s) (b s) * (Q s)ᵀ
  have hGGInv : G s * GInv = 1 := by
    dsimp [G, GInv, Q, R]
    rw [Matrix.mul_assoc (Q s) (R s) (iwasawaRInv (a s) (b s) * (Q s)ᵀ),
      ← Matrix.mul_assoc (R s) (iwasawaRInv (a s) (b s)) (Q s)ᵀ,
      iwasawaR_mul_inv ha0, Matrix.one_mul, so2Rot_mul_transpose]
  have hGInvT_Gt : GInvᵀ * (G s)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, hGGInv, Matrix.transpose_one]
  have hJ_G_eq : J₂ * G s = GInvᵀ * J₂ := by
    calc
      J₂ * G s = 1 * (J₂ * G s) := (Matrix.one_mul _).symm
      _ = (GInvᵀ * (G s)ᵀ) * (J₂ * G s) := by rw [hGInvT_Gt]
      _ = GInvᵀ * ((G s)ᵀ * (J₂ * G s)) := Matrix.mul_assoc _ _ _
      _ = GInvᵀ * J₂ := by rw [hGtJG]
  constructor
  · intro hcan
    have h1 : GInvᵀ.map ((↑) : ℝ → ℂ) *ᵥ (J₂ℂ *ᵥ y') =
        GInvᵀ.map ((↑) : ℝ → ℂ) *ᵥ ((-z) • M.map ((↑) : ℝ → ℂ) *ᵥ y s) :=
      congrArg (fun v => GInvᵀ.map ((↑) : ℝ → ℂ) *ᵥ v) hcan
    rw [hJ2ℂ, Matrix.mulVec_mulVec, ← matrix_map_ofReal_mul, ← hJ_G_eq] at h1
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← matrix_map_ofReal_mul, ← hGtG,
      ← Matrix.mul_assoc GInvᵀ (G s)ᵀ (G s), hGInvT_Gt, Matrix.one_mul] at h1
    calc
      -((J₂ * G s).map ((↑) : ℝ → ℂ) *ᵥ y')
          = -((-z) • ((G s).map ((↑) : ℝ → ℂ) *ᵥ y s)) := congrArg Neg.neg h1
      _ = z • Ψ s := by
          dsimp [Ψ]
          rw [← neg_smul, neg_neg]
  · intro hdir
    have h1 : -((G s)ᵀ.map ((↑) : ℝ → ℂ) *ᵥ (-((J₂ * G s).map ((↑) : ℝ → ℂ) *ᵥ y'))) =
        -((G s)ᵀ.map ((↑) : ℝ → ℂ) *ᵥ (z • Ψ s)) :=
      congrArg (fun v => -((G s)ᵀ.map ((↑) : ℝ → ℂ) *ᵥ v)) hdir
    rw [Matrix.mulVec_neg, neg_neg, Matrix.mulVec_mulVec, ← matrix_map_ofReal_mul,
      hGtJG, ← hJ2ℂ] at h1
    dsimp [Ψ] at h1
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← matrix_map_ofReal_mul, hGtG, ← neg_smul] at h1
    exact h1

theorem symplectic_wronskian_constant
    {V : Matrix (Fin 2) (Fin 2) ℂ} (hV : Vᵀ = V)
    {Ψ₁ Ψ₂ : ℝ → Fin 2 → ℂ} {Ψ₁' Ψ₂' : Fin 2 → ℂ} {s : ℝ} {z : ℂ}
    (hΨ₁ : HasDerivAt Ψ₁ Ψ₁' s) (hΨ₂ : HasDerivAt Ψ₂ Ψ₂' s)
    (hode₁ : -(J₂ℂ *ᵥ Ψ₁') + V *ᵥ Ψ₁ s = z • Ψ₁ s)
    (hode₂ : -(J₂ℂ *ᵥ Ψ₂') + V *ᵥ Ψ₂ s = z • Ψ₂ s) :
    HasDerivAt (fun t => Ψ₁ t 0 * Ψ₂ t 1 - Ψ₁ t 1 * Ψ₂ t 0) 0 s := by
  have h10 : HasDerivAt (fun t => Ψ₁ t 0) (Ψ₁' 0) s := (hasDerivAt_pi.mp hΨ₁) 0
  have h11 : HasDerivAt (fun t => Ψ₁ t 1) (Ψ₁' 1) s := (hasDerivAt_pi.mp hΨ₁) 1
  have h20 : HasDerivAt (fun t => Ψ₂ t 0) (Ψ₂' 0) s := (hasDerivAt_pi.mp hΨ₂) 0
  have h21 : HasDerivAt (fun t => Ψ₂ t 1) (Ψ₂' 1) s := (hasDerivAt_pi.mp hΨ₂) 1
  have hW : HasDerivAt (fun t => Ψ₁ t 0 * Ψ₂ t 1 - Ψ₁ t 1 * Ψ₂ t 0)
      (Ψ₁' 0 * Ψ₂ s 1 + Ψ₁ s 0 * Ψ₂' 1 - (Ψ₁' 1 * Ψ₂ s 0 + Ψ₁ s 1 * Ψ₂' 0)) s :=
    (h10.mul h21).sub (h11.mul h20)
  have hV10 : V 1 0 = V 0 1 := by
    simpa [Matrix.transpose_apply] using congrFun (congrFun hV 0) 1
  have h₁0 := congrFun hode₁ 0
  have h₁1 := congrFun hode₁ 1
  have h₂0 := congrFun hode₂ 0
  have h₂1 := congrFun hode₂ 1
  simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.mulVec, dotProduct, Fin.sum_univ_two, J₂ℂ, J₂, Matrix.map_apply,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_zero,
    Complex.ofReal_neg, Complex.ofReal_one] at h₁0 h₁1 h₂0 h₂1
  have hzero :
      Ψ₁' 0 * Ψ₂ s 1 + Ψ₁ s 0 * Ψ₂' 1 - (Ψ₁' 1 * Ψ₂ s 0 + Ψ₁ s 1 * Ψ₂' 0) = 0 := by
    linear_combination
      -(Ψ₂ s 1 * h₁1) - Ψ₂ s 0 * h₁0 + Ψ₁ s 0 * h₂0 + Ψ₁ s 1 * h₂1 +
        (Ψ₁ s 0 * Ψ₂ s 1 - Ψ₁ s 1 * Ψ₂ s 0) * hV10
  rwa [hzero] at hW

/-! ## 2. Exact Witten Supersymmetry vs. Chiral-Breaking Mass -/

theorem chiral_anticomm_pauli (v₁ v₂ : ℝ) :
    (v₁ • σz + v₂ • σx) * σz + σz * (v₁ • σz + v₂ • σx) =
      (2 * v₁) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.mul_smul, σz_sq]
  have h1 : v₂ • (σx * σz) + v₂ • (σz * σx) = 0 := by
    rw [← smul_add, add_comm (σx * σz), pauli_anticomm, smul_zero]
  calc
    v₁ • 1 + v₂ • (σx * σz) + (v₁ • 1 + v₂ • (σz * σx))
        = (v₁ • 1 + v₁ • 1) + (v₂ • (σx * σz) + v₂ • (σz * σx)) := by abel
    _ = (2 * v₁) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
        rw [h1, add_zero, ← add_smul]
        congr 1
        ring

theorem real_char_chiral_vanishing (a a' : ℝ) :
    diracPotentialV a a' 0 0 0 = (a' / a) • σx := by
  simp [diracPotentialV]

/-- Witten supersymmetric Dirac operator `D_w = [0, ∂_s + w; -∂_s + w, 0]`. -/
def wittenOp (w : ℝ → ℂ) (Ψ : ℝ → Fin 2 → ℂ) (u : ℝ) : Fin 2 → ℂ :=
  ![deriv (fun r => Ψ r 1) u + w u * Ψ u 1, -deriv (fun r => Ψ r 0) u + w u * Ψ u 0]

theorem witten_susy_square_factorization
    {ψ₁ ψ₂ w : ℝ → ℂ} {s : ℝ}
    (hψ₁ : ContDiffAt ℝ 2 ψ₁ s) (hψ₂ : ContDiffAt ℝ 2 ψ₂ s) (hw : ContDiffAt ℝ 1 w s) :
    let D_w : (ℝ → Fin 2 → ℂ) → (ℝ → Fin 2 → ℂ) :=
      fun Ψ u => ![deriv (fun r => Ψ r 1) u + w u * Ψ u 1,
        -deriv (fun r => Ψ r 0) u + w u * Ψ u 0]
    D_w (D_w (fun u => ![ψ₁ u, ψ₂ u])) s 0 =
        -iteratedDeriv 2 ψ₁ s + (w s ^ 2 + deriv w s) * ψ₁ s ∧
      D_w (D_w (fun u => ![ψ₁ u, ψ₂ u])) s 1 =
        -iteratedDeriv 2 ψ₂ s + (w s ^ 2 - deriv w s) * ψ₂ s := by
  intro D_w
  have hdψ₁ : DifferentiableAt ℝ ψ₁ s := hψ₁.differentiableAt (by decide)
  have hdψ₂ : DifferentiableAt ℝ ψ₂ s := hψ₂.differentiableAt (by decide)
  have hdw : DifferentiableAt ℝ w s := hw.differentiableAt (by decide)
  have hddψ₁ : DifferentiableAt ℝ (deriv ψ₁) s :=
    (hψ₁.derivWithin (m := 1) (by decide)).differentiableAt (by decide)
  have hddψ₂ : DifferentiableAt ℝ (deriv ψ₂) s :=
    (hψ₂.derivWithin (m := 1) (by decide)).differentiableAt (by decide)
  have hD1 : (fun r => D_w (fun u => ![ψ₁ u, ψ₂ u]) r 1) =
      fun r => -deriv ψ₁ r + w r * ψ₁ r := rfl
  have hD0 : (fun r => D_w (fun u => ![ψ₁ u, ψ₂ u]) r 0) =
      fun r => deriv ψ₂ r + w r * ψ₂ r := rfl
  have hderiv1 :
      HasDerivAt (fun r => -deriv ψ₁ r + w r * ψ₁ r)
        (-deriv (deriv ψ₁) s + (deriv w s * ψ₁ s + w s * deriv ψ₁ s)) s :=
    hddψ₁.hasDerivAt.neg.add (hdw.hasDerivAt.mul hdψ₁.hasDerivAt)
  have hderiv0 :
      HasDerivAt (fun r => deriv ψ₂ r + w r * ψ₂ r)
        (deriv (deriv ψ₂) s + (deriv w s * ψ₂ s + w s * deriv ψ₂ s)) s :=
    hddψ₂.hasDerivAt.add (hdw.hasDerivAt.mul hdψ₂.hasDerivAt)
  have hit1 : iteratedDeriv 2 ψ₁ s = deriv (deriv ψ₁) s := by
    simp [iteratedDeriv_succ']
  have hit2 : iteratedDeriv 2 ψ₂ s = deriv (deriv ψ₂) s := by
    simp [iteratedDeriv_succ']
  constructor
  · change deriv (fun r => D_w (fun u => ![ψ₁ u, ψ₂ u]) r 1) s +
        w s * D_w (fun u => ![ψ₁ u, ψ₂ u]) s 1 =
      -iteratedDeriv 2 ψ₁ s + (w s ^ 2 + deriv w s) * ψ₁ s
    rw [hD1, hderiv1.deriv, hit1]
    dsimp [D_w]
    ring
  · change -deriv (fun r => D_w (fun u => ![ψ₁ u, ψ₂ u]) r 0) s +
        w s * D_w (fun u => ![ψ₁ u, ψ₂ u]) s 0 =
      -iteratedDeriv 2 ψ₂ s + (w s ^ 2 - deriv w s) * ψ₂ s
    rw [hD0, hderiv0.deriv, hit2]
    dsimp [D_w]
    ring

/-! ## 3. Causal Prime Light-Cone Locality & Soliton Barrier vs. Rallis–Theta Shield -/

/-- The KGL integral operator `(I + K_r) g(u) = g(u) + ∫_0^r k(u - v) g(v) dv`. -/
def kglOp (k : ℝ → ℂ) (r : ℝ) (g : ℝ → ℂ) (u : ℝ) : ℂ :=
  g u + ∫ v in (0 : ℝ)..r, k (u - v) * g v

theorem kgl_causal_lightcone_agreement
    {k₁ k₂ g₁ g₂ : ℝ → ℂ} {s_crit r : ℝ}
    (hk : ∀ u, |u| ≤ 2 * s_crit → k₁ u = k₂ u)
    (hr : r ∈ Set.Icc 0 (2 * s_crit))
    (hint₁ : ∀ u ∈ Set.Icc 0 r, IntervalIntegrable (fun v => k₁ (u - v) * g₁ v) volume 0 r)
    (hint₂ : ∀ u ∈ Set.Icc 0 r, IntervalIntegrable (fun v => k₂ (u - v) * g₂ v) volume 0 r)
    (hg₁ : ∀ u ∈ Set.Icc 0 r, kglOp k₁ r g₁ u = -k₁ u)
    (hg₂ : ∀ u ∈ Set.Icc 0 r, kglOp k₂ r g₂ u = -k₂ u)
    (hinv : ∀ h : ℝ → ℂ,
      (∀ u ∈ Set.Icc 0 r, IntervalIntegrable (fun v => k₁ (u - v) * h v) volume 0 r) →
      (∀ u ∈ Set.Icc 0 r, kglOp k₁ r h u = 0) →
      ∀ u ∈ Set.Icc 0 r, h u = 0) :
    (∀ u ∈ Set.Icc 0 r, g₁ u = g₂ u) ∧ g₁ r = g₂ r := by
  have hlag : ∀ u ∈ Set.Icc 0 r, ∀ v ∈ Set.Icc 0 r, k₁ (u - v) = k₂ (u - v) := by
    intro u hu v hv
    apply hk
    rw [abs_le]
    constructor <;> linarith [hu.1, hu.2, hv.1, hv.2, hr.2]
  have hint₁₂ : ∀ u ∈ Set.Icc 0 r,
      IntervalIntegrable (fun v => k₁ (u - v) * g₂ v) volume 0 r := by
    intro u hu
    refine (hint₂ u hu).congr (fun v hv => ?_)
    rw [Set.uIoc_of_le hr.1] at hv
    rw [hlag u hu v (Set.Ioc_subset_Icc_self hv)]
  have hint_diff : ∀ u ∈ Set.Icc 0 r,
      IntervalIntegrable (fun v => k₁ (u - v) * (g₁ v - g₂ v)) volume 0 r := by
    intro u hu
    simpa [mul_sub] using (hint₁ u hu).sub (hint₁₂ u hu)
  have hker : ∀ u ∈ Set.Icc 0 r, kglOp k₁ r (fun v => g₁ v - g₂ v) u = 0 := by
    intro u hu
    have hku : k₁ u = k₂ u := by
      apply hk
      rw [abs_le]
      constructor <;> linarith [hu.1, hu.2, hr.2]
    have hcongr :
        ∫ v in (0 : ℝ)..r, k₁ (u - v) * g₂ v = ∫ v in (0 : ℝ)..r, k₂ (u - v) * g₂ v := by
      refine intervalIntegral.integral_congr (fun v hv => ?_)
      rw [Set.uIcc_of_le hr.1] at hv
      rw [hlag u hu v hv]
    have hlin :
        ∫ v in (0 : ℝ)..r, k₁ (u - v) * (g₁ v - g₂ v) =
          (∫ v in (0 : ℝ)..r, k₁ (u - v) * g₁ v) - ∫ v in (0 : ℝ)..r, k₁ (u - v) * g₂ v := by
      simp_rw [mul_sub]
      exact intervalIntegral.integral_sub (hint₁ u hu) (hint₁₂ u hu)
    have h1 := hg₁ u hu
    have h2 := hg₂ u hu
    dsimp [kglOp] at h1 h2 ⊢
    rw [hlin, hcongr]
    calc
      g₁ u - g₂ u +
          ((∫ v in (0 : ℝ)..r, k₁ (u - v) * g₁ v) - ∫ v in (0 : ℝ)..r, k₂ (u - v) * g₂ v)
          = (g₁ u + ∫ v in (0 : ℝ)..r, k₁ (u - v) * g₁ v) -
              (g₂ u + ∫ v in (0 : ℝ)..r, k₂ (u - v) * g₂ v) := by ring
      _ = -k₁ u - -k₂ u := by rw [h1, h2]
      _ = 0 := by rw [hku]; ring
  have heq : ∀ u ∈ Set.Icc 0 r, g₁ u = g₂ u := by
    intro u hu
    exact sub_eq_zero.mp (hinv (fun v => g₁ v - g₂ v) hint_diff hker u hu)
  exact ⟨heq, heq r ⟨hr.1, le_rfl⟩⟩

theorem kgl_coercive_injective {k : ℝ → ℂ} {r : ℝ}
    (hcoerc : ∀ h : ℝ → ℂ,
      (∀ u ∈ Set.Icc 0 r, IntervalIntegrable (fun v => k (u - v) * h v) volume 0 r) →
      (∃ u ∈ Set.Icc 0 r, h u ≠ 0) →
      0 < (∫ u in (0 : ℝ)..r, starRingEnd ℂ (h u) * kglOp k r h u).re) :
    ∀ h : ℝ → ℂ,
      (∀ u ∈ Set.Icc 0 r, IntervalIntegrable (fun v => k (u - v) * h v) volume 0 r) →
      (∀ u ∈ Set.Icc 0 r, kglOp k r h u = 0) →
      ∀ u ∈ Set.Icc 0 r, h u = 0 := by
  intro h hint hker u hu
  by_contra hne
  have hr : 0 ≤ r := le_trans hu.1 hu.2
  have hpos := hcoerc h hint ⟨u, hu, hne⟩
  have hzero : ∫ v in (0 : ℝ)..r, starRingEnd ℂ (h v) * kglOp k r h v = 0 := by
    have hcongr :
        ∫ v in (0 : ℝ)..r, starRingEnd ℂ (h v) * kglOp k r h v =
          ∫ _v in (0 : ℝ)..r, (0 : ℂ) := by
      refine intervalIntegral.integral_congr (fun v hv => ?_)
      rw [Set.uIcc_of_le hr] at hv
      rw [hker v hv, mul_zero]
    rw [hcongr, intervalIntegral.integral_zero]
  rw [hzero, Complex.zero_re] at hpos
  exact lt_irrefl 0 hpos

theorem soliton_susy_wall_blowup
    {κ s s_c : ℝ} (hκ : κ ∈ ({-1, 1} : Set ℝ)) (hs : s ≠ s_c) :
    let w : ℝ → ℝ := fun t => κ / (t - s_c)
    w s ^ 2 + deriv w s = 2 / (s - s_c) ^ 2 ∨
      w s ^ 2 - deriv w s = 2 / (s - s_c) ^ 2 := by
  intro w
  have hsub : s - s_c ≠ 0 := sub_ne_zero.mpr hs
  have hlin : HasDerivAt (fun t => t - s_c) 1 s := (hasDerivAt_id s).sub_const s_c
  have hw : HasDerivAt w (-κ / (s - s_c) ^ 2) s := by
    convert (hlin.inv hsub).const_mul κ using 1
    · ext t
      exact (div_eq_mul_inv κ (t - s_c)).symm
    · ring
  rw [hw.deriv]
  rcases hκ with rfl | rfl
  · left
    dsimp [w]
    field_simp
    ring
  · right
    dsimp [w]
    field_simp
    ring

theorem global_kgl_coercivity {α : Type*} [Norm α] (form : α → ℝ) (f : α)
    (hform : 0 ≤ form f) :
    ‖f‖ ^ 2 ≤ ‖f‖ ^ 2 + form f :=
  le_add_of_nonneg_right hform

theorem rallis_theta_form_nonneg {ι : Type*} (S : Finset ι) (m γ : ι → ℝ) (δ : ℝ)
    (fhat : ι → ℂ) (hm : ∀ i ∈ S, 0 ≤ m i) :
    0 ≤ ∑ i ∈ S, m i * (Real.sinc (γ i * δ / 4)) ^ 4 * ‖fhat i‖ ^ 2 := by
  refine Finset.sum_nonneg (fun i hi => ?_)
  refine mul_nonneg (mul_nonneg (hm i hi) ?_) (sq_nonneg _)
  exact Even.pow_nonneg (by decide : Even 4) _

/-! ## 4. Exact Confining `16 π² q⁻² exp(4s)` WKB `T log T` Integral -/

theorem confining_wkb_exact_action {q γ : ℝ} (hq : 0 < q) (hγ : 4 * Real.pi / q < γ) :
    let s_star : ℝ := (1 / 2 : ℝ) * Real.log (q * γ / (4 * Real.pi))
    let u₀ : ℝ := 4 * Real.pi / (q * γ)
    (1 / Real.pi) *
        ∫ s in (0 : ℝ)..s_star, Real.sqrt (γ ^ 2 - 16 * Real.pi ^ 2 / q ^ 2 * Real.exp (4 * s)) =
      (γ / (2 * Real.pi)) *
        (Real.log ((1 + Real.sqrt (1 - u₀ ^ 2)) / u₀) - Real.sqrt (1 - u₀ ^ 2)) := by
  intro s_star u₀
  have hpi : 0 < Real.pi := Real.pi_pos
  have h4pi : 0 < 4 * Real.pi := by positivity
  have hqγ : 4 * Real.pi < q * γ := (div_lt_iff₀' hq).mp hγ
  have hγpos : 0 < γ := lt_trans (div_pos h4pi hq) hγ
  have hu₀_pos : 0 < u₀ := by positivity
  have hu₀_lt_one : u₀ < 1 := (div_lt_one (by positivity)).mpr hqγ
  have hratio_gt_one : 1 < q * γ / (4 * Real.pi) := (one_lt_div h4pi).mpr hqγ
  have hs_pos : 0 < s_star := mul_pos (by norm_num) (Real.log_pos hratio_gt_one)
  let u : ℝ → ℝ := fun s => u₀ * Real.exp (2 * s)
  let F : ℝ → ℝ := fun s =>
    (γ / 2) * (Real.sqrt (1 - u s ^ 2) - Real.log ((1 + Real.sqrt (1 - u s ^ 2)) / u s))
  let f : ℝ → ℝ := fun s =>
    Real.sqrt (γ ^ 2 - 16 * Real.pi ^ 2 / q ^ 2 * Real.exp (4 * s))
  have hu_pos : ∀ s : ℝ, 0 < u s := fun s => mul_pos hu₀_pos (Real.exp_pos (2 * s))
  have hnum_pos : ∀ s : ℝ, 0 < 1 + Real.sqrt (1 - u s ^ 2) := fun s =>
    add_pos_of_pos_of_nonneg one_pos (Real.sqrt_nonneg _)
  have hcont_F : ContinuousOn F (Set.Icc 0 s_star) := by
    have hcont_u : Continuous u :=
      continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
    have hcont_r : Continuous (fun s => Real.sqrt (1 - u s ^ 2)) :=
      Real.continuous_sqrt.comp (continuous_const.sub (hcont_u.pow 2))
    have hcont_arg : Continuous (fun s => (1 + Real.sqrt (1 - u s ^ 2)) / u s) :=
      (continuous_const.add hcont_r).div hcont_u (fun s => (hu_pos s).ne')
    have hcont_log : Continuous (fun s => Real.log ((1 + Real.sqrt (1 - u s ^ 2)) / u s)) :=
      Continuous.log hcont_arg (fun s => (div_pos (hnum_pos s) (hu_pos s)).ne')
    exact (continuous_const.mul (hcont_r.sub hcont_log)).continuousOn
  have hderiv_F : ∀ s ∈ Set.Ioo 0 s_star, HasDerivAt F (f s) s := by
    intro s hs
    have hus_pos : 0 < u s := hu_pos s
    have h2s_lt : 2 * s < Real.log (q * γ / (4 * Real.pi)) := by
      have := hs.2
      dsimp [s_star] at this
      linarith
    have hexp_lt : Real.exp (2 * s) < q * γ / (4 * Real.pi) := by
      calc
        Real.exp (2 * s) < Real.exp (Real.log (q * γ / (4 * Real.pi))) :=
          Real.exp_lt_exp.mpr h2s_lt
        _ = q * γ / (4 * Real.pi) := Real.exp_log (by positivity)
    have hus_lt_one : u s < 1 := by
      dsimp [u, u₀]
      calc
        4 * Real.pi / (q * γ) * Real.exp (2 * s)
            < 4 * Real.pi / (q * γ) * (q * γ / (4 * Real.pi)) :=
              mul_lt_mul_of_pos_left hexp_lt hu₀_pos
        _ = 1 := by field_simp
    have h1mu2_pos : 0 < 1 - u s ^ 2 := by
      have : u s ^ 2 < 1 := by nlinarith
      linarith
    have hr_pos : 0 < Real.sqrt (1 - u s ^ 2) := Real.sqrt_pos.mpr h1mu2_pos
    have hu_deriv : HasDerivAt u (2 * u s) s := by
      have h2s : HasDerivAt (fun t : ℝ => 2 * t) 2 s := by
        simpa using (hasDerivAt_id s).const_mul (2 : ℝ)
      have hexp : HasDerivAt (fun t => Real.exp (2 * t)) (Real.exp (2 * s) * 2) s :=
        (Real.hasDerivAt_exp (2 * s)).comp s h2s
      simpa [u, mul_assoc, mul_left_comm, mul_comm] using hexp.const_mul u₀
    have h1mu2_deriv : HasDerivAt (fun t => 1 - u t ^ 2) (-(4 * u s ^ 2)) s := by
      have hu2 : HasDerivAt (fun t => u t ^ 2) (2 * u s ^ (2 - 1) * (2 * u s)) s :=
        hu_deriv.pow 2
      have hsub := (hasDerivAt_const s (1 : ℝ)).sub hu2
      convert hsub using 1
      ring
    have hr_deriv : HasDerivAt (fun t => Real.sqrt (1 - u t ^ 2))
        (-(2 * u s ^ 2) / Real.sqrt (1 - u s ^ 2)) s := by
      have h := h1mu2_deriv.sqrt h1mu2_pos.ne'
      convert h using 1
      field_simp
      ring
    have hlog_num : HasDerivAt (fun t => Real.log (1 + Real.sqrt (1 - u t ^ 2)))
        ((-(2 * u s ^ 2) / Real.sqrt (1 - u s ^ 2)) / (1 + Real.sqrt (1 - u s ^ 2))) s := by
      convert ((hasDerivAt_const s (1 : ℝ)).add hr_deriv).log (hnum_pos s).ne' using 1
      simp only [Pi.add_apply]
      ring
    have hlog_u : HasDerivAt (fun t => Real.log (u t)) 2 s := by
      have h := hu_deriv.log hus_pos.ne'
      convert h using 1
      field_simp
    have hF_eq : F = fun t =>
        (γ / 2) * (Real.sqrt (1 - u t ^ 2) - Real.log (1 + Real.sqrt (1 - u t ^ 2)) +
          Real.log (u t)) := by
      ext t
      dsimp [F]
      rw [Real.log_div (hnum_pos t).ne' (hu_pos t).ne']
      ring
    have hF_deriv : HasDerivAt F
        ((γ / 2) * ((-(2 * u s ^ 2) / Real.sqrt (1 - u s ^ 2)) -
          (-(2 * u s ^ 2) / Real.sqrt (1 - u s ^ 2)) / (1 + Real.sqrt (1 - u s ^ 2)) + 2)) s := by
      rw [hF_eq]
      exact ((hr_deriv.sub hlog_num).add hlog_u).const_mul (γ / 2)
    have hr_sq : Real.sqrt (1 - u s ^ 2) ^ 2 = 1 - u s ^ 2 := Real.sq_sqrt h1mu2_pos.le
    have h1pr_ne : 1 + Real.sqrt (1 - u s ^ 2) ≠ 0 := (hnum_pos s).ne'
    have hr_ne : Real.sqrt (1 - u s ^ 2) ≠ 0 := hr_pos.ne'
    have hderiv_val :
        (γ / 2) * ((-(2 * u s ^ 2) / Real.sqrt (1 - u s ^ 2)) -
          (-(2 * u s ^ 2) / Real.sqrt (1 - u s ^ 2)) / (1 + Real.sqrt (1 - u s ^ 2)) + 2) =
          f s := by
      have hident :
          (γ / 2) * ((-(2 * u s ^ 2) / Real.sqrt (1 - u s ^ 2)) -
            (-(2 * u s ^ 2) / Real.sqrt (1 - u s ^ 2)) / (1 + Real.sqrt (1 - u s ^ 2)) + 2) =
            γ * Real.sqrt (1 - u s ^ 2) := by
        set x := u s
        set r := Real.sqrt (1 - u s ^ 2)
        have hr_sq' : r ^ 2 = 1 - x ^ 2 := hr_sq
        field_simp
        nlinarith [hr_sq']
      have hf_eq : γ * Real.sqrt (1 - u s ^ 2) = f s := by
        dsimp [f]
        conv_lhs => rw [← Real.sqrt_sq hγpos.le, ← Real.sqrt_mul (sq_nonneg γ)]
        congr 1
        dsimp [u, u₀]
        have hexp4 : Real.exp (2 * s) ^ 2 = Real.exp (4 * s) := by
          rw [← Real.exp_nat_mul]
          congr 1
          ring
        calc
          γ ^ 2 * (1 - (4 * Real.pi / (q * γ) * Real.exp (2 * s)) ^ 2)
              = γ ^ 2 - γ ^ 2 * (4 * Real.pi / (q * γ)) ^ 2 * Real.exp (2 * s) ^ 2 := by ring
          _ = γ ^ 2 - 16 * Real.pi ^ 2 / q ^ 2 * Real.exp (4 * s) := by
              rw [hexp4]
              field_simp
              ring
      exact hident.trans hf_eq
    rwa [hderiv_val] at hF_deriv
  have hint_f : IntervalIntegrable f volume 0 s_star := by
    have hcont_f : Continuous f :=
      Real.continuous_sqrt.comp
        (continuous_const.sub (continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul continuous_id))))
    exact hcont_f.intervalIntegrable 0 s_star
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs_pos.le hcont_F hderiv_F hint_f
  have hus_star : u s_star = 1 := by
    dsimp [u, u₀, s_star]
    have h2s : 2 * ((1 / 2 : ℝ) * Real.log (q * γ / (4 * Real.pi))) =
        Real.log (q * γ / (4 * Real.pi)) := by ring
    rw [h2s, Real.exp_log (by positivity)]
    field_simp
  have hF_star : F s_star = 0 := by
    dsimp [F]
    rw [hus_star]
    simp
  have hus_zero : u 0 = u₀ := by
    dsimp [u]
    simp
  have hF_zero : F 0 =
      (γ / 2) * (Real.sqrt (1 - u₀ ^ 2) - Real.log ((1 + Real.sqrt (1 - u₀ ^ 2)) / u₀)) := by
    dsimp [F]
    rw [hus_zero]
  change (1 / Real.pi) * ∫ s in (0 : ℝ)..s_star, f s =
    (γ / (2 * Real.pi)) * (Real.log ((1 + Real.sqrt (1 - u₀ ^ 2)) / u₀) - Real.sqrt (1 - u₀ ^ 2))
  rw [hftc, hF_star, zero_sub, hF_zero]
  ring

end HilbertPolyaAlpoge

end
