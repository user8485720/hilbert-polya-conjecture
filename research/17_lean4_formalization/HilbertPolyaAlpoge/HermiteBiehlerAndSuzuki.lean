module

public import HilbertPolyaAlpoge.CoreDefs
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Convex.Mul
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Topology.Algebra.InfiniteSum.Order

@[expose] public section

/-!
# Hermite–Biehler Structure, de Branges Canonical Systems, Suzuki Inner Functions, & Trace-Power Simplicity Certificates

Formalizes Sections 8, 9, and 10 (HP-IV) of the Hilbert–Pólya–Alpöge GRH blueprint:
1. **Strict Hermite–Biehler Positivity & Real-Zero Characterization** (Theorem 8.2 / `thm:m05-strict-hb`):
   structure function `hbStructure ξ z := ξ z + i ξ'(z)`, Schwarz reflection `E^# = ξ - i ξ'`,
   squared-norm defect identity, Hadamard logarithmic derivative negativity on `ℂ_+`,
   and the equivalence between strict Hermite–Biehler positivity and real zeros.
2. **de Branges Reproducing Kernel & Strict Phase Monotonicity** (Proposition 8.3 / `prop:m05-kernel-phase`):
   algebraic kernel identity `K_χ(z, w)`, diagonal positivity on `ℂ_+`, off-zero and polar
   phase-derivative formulas, and the `1 / m > 0` multiplicity law at zeros.
3. **Canonical Systems Symplectic Lagrange Identity & Real/Complex Parity** (Lemma 9.1 & Theorem 9.2(3)):
   Liouville trace vanishing `tr(J₂ M) = 0`, the symplectic Lagrange derivative identity for
   `Y(t, w)^* J₂ Y(t, z)`, symplectic pairing invariance `Y(t, conj z)^* J₂ Y(t, z) = J₂`,
   and characterization of diagonal real-character Hamiltonians via `σ_z M σ_z = M`.
4. **Suzuki Meromorphic Inner Function Theorem** (Theorem 9.3 / `thm:m06-suzuki-inner`):
   unit-disk/upper-half-plane Blaschke factors, strict contraction on `ℂ_+`, unimodularity on `ℝ`,
   finite Suzuki products, and strictly positive boundary phase derivative.
5. **Suzuki Jensen–Bessel Trace-Power & Finite Simplicity Window Certificate** (Theorem 10.5 / `thm:m07-trace-power-simplicity`):
   Jensen–Bessel even trace-power monotonicity for indefinite symmetric compressions,
   non-negative arithmetic defect bounds, and the finite simplicity window certificate `E_W = 0`.
-/

noncomputable section

open Complex Matrix
open scoped BigOperators

namespace HilbertPolyaAlpoge

/-! ## 1. Strict Hermite–Biehler Positivity & Real-Zero Characterization (Theorem 8.2) -/

/-- Hermite–Biehler structure function `E(z) = ξ(z) + i ξ'(z)` associated with a real-entire `ξ`. -/
def hbStructure (ξ : ℂ → ℂ) (z : ℂ) : ℂ :=
  ξ z + Complex.I * deriv ξ z

/-- If `ξ` is real on `ℝ` in the Schwarz-reflection sense (`ξ^# = ξ`), then `(ξ')^# = ξ'`. -/
theorem schwarzReflect_deriv {ξ : ℂ → ℂ} (hξ : schwarzReflect ξ = ξ) :
    schwarzReflect (deriv ξ) = deriv ξ := by
  have hcomp : schwarzReflect ξ = starRingEnd ℂ ∘ ξ ∘ starRingEnd ℂ := rfl
  have hderiv : deriv (starRingEnd ℂ ∘ ξ ∘ starRingEnd ℂ) =
      starRingEnd ℂ ∘ deriv ξ ∘ starRingEnd ℂ := deriv_conj_conj
  have hL : deriv (schwarzReflect ξ) = deriv ξ := congrArg deriv hξ
  calc
    schwarzReflect (deriv ξ) = starRingEnd ℂ ∘ deriv ξ ∘ starRingEnd ℂ := rfl
    _ = deriv (starRingEnd ℂ ∘ ξ ∘ starRingEnd ℂ) := hderiv.symm
    _ = deriv (schwarzReflect ξ) := by rw [← hcomp]
    _ = deriv ξ := hL

/-- Schwarz reflection of the structure function `hbStructure ξ`: `E^#(z) = ξ(z) - i ξ'(z)`. -/
theorem schwarzReflect_hbStructure {ξ : ℂ → ℂ} (hξ : schwarzReflect ξ = ξ)
    (hdiff : Differentiable ℂ ξ) (z : ℂ) :
    schwarzReflect (hbStructure ξ) z = ξ z - Complex.I * deriv ξ z := by
  have hξ_eq : ξ (starRingEnd ℂ z) = starRingEnd ℂ (ξ z) := by
    have hz := congrFun hξ z
    simpa [schwarzReflect] using congrArg (starRingEnd ℂ) hz
  have hconj_deriv :
      HasDerivAt (starRingEnd ℂ ∘ ξ ∘ starRingEnd ℂ)
        (starRingEnd ℂ (deriv ξ (starRingEnd ℂ z))) z := by
    simpa using (hdiff (starRingEnd ℂ z)).hasDerivAt.conj_conj
  have hfun : (starRingEnd ℂ ∘ ξ ∘ starRingEnd ℂ) = ξ := by
    ext w
    simpa [schwarzReflect, Function.comp_def] using congrFun hξ w
  rw [hfun] at hconj_deriv
  have hd_eq : starRingEnd ℂ (deriv ξ (starRingEnd ℂ z)) = deriv ξ z :=
    hconj_deriv.unique (hdiff z).hasDerivAt
  simp only [schwarzReflect_apply, hbStructure, map_add, map_mul, Complex.conj_I,
    neg_mul, ← sub_eq_add_neg]
  rw [hξ_eq, Complex.conj_conj, hd_eq]

/-- Fundamental Hermite–Biehler norm-squared defect identity:
`‖a + i b‖^2 - ‖a - i b‖^2 = -4 Im(b * conj a)`. -/
theorem hb_normSq_diff_identity (a b : ℂ) :
    ‖a + Complex.I * b‖ ^ 2 - ‖a - Complex.I * b‖ ^ 2 = -4 * (b * starRingEnd ℂ a).im := by
  rw [← Complex.normSq_eq_norm_sq (a + Complex.I * b), ← Complex.normSq_eq_norm_sq (a - Complex.I * b)]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im]
  ring

/-- Quotient form of the Hermite–Biehler norm-squared defect identity for `a ≠ 0`. -/
theorem hb_normSq_diff_identity_div {a : ℂ} (ha : a ≠ 0) (b : ℂ) :
    ‖a + Complex.I * b‖ ^ 2 - ‖a - Complex.I * b‖ ^ 2 = -4 * ‖a‖ ^ 2 * (b / a).im := by
  rw [hb_normSq_diff_identity a b]
  have ha_sq : ‖a‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr ha)
  have hmul : a * starRingEnd ℂ a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
    rw [← Complex.normSq_eq_norm_sq]
    apply Complex.ext
    · simp [Complex.normSq_apply]
    · simp [Complex.normSq_apply]; ring
  have hdiv : b / a = (b * starRingEnd ℂ a) / ((‖a‖ ^ 2 : ℝ) : ℂ) := by
    have hconj_ne : starRingEnd ℂ a ≠ 0 := star_ne_zero.mpr ha
    rw [← hmul, mul_div_mul_right b a hconj_ne]
  have him : (b / a).im = (b * starRingEnd ℂ a).im / ‖a‖ ^ 2 := by
    rw [hdiv, Complex.div_ofReal_im]
  rw [him]
  field_simp [ha_sq]

/-- Helper for the imaginary part of a single Hadamard logarithmic derivative term. -/
private theorem hadamard_term_im (m : ℕ) (γ : ℝ) (z : ℂ) :
    ((m : ℂ) * (1 / (z - (γ : ℂ)) + 1 / (γ : ℂ))).im =
      -(m : ℝ) * z.im / ‖z - (γ : ℂ)‖ ^ 2 := by
  have h1 : (1 / (γ : ℂ)).im = 0 := by
    have : (1 / (γ : ℂ)) = ((1 / (γ : ℝ) : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.ofReal_im]
  have h2 : (1 / (z - (γ : ℂ))).im = -z.im / ‖z - (γ : ℂ)‖ ^ 2 := by
    rw [one_div, Complex.inv_im, Complex.normSq_eq_norm_sq]
    simp [Complex.sub_im]
  have hm : (m : ℂ) = ((m : ℝ) : ℂ) := by push_cast; rfl
  rw [hm]
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
    Complex.add_im, h1, h2]
  ring

/-- Explicit imaginary part of a convergent Hadamard logarithmic derivative on `ℂ_+`. -/
theorem hadamard_logDeriv_im_eq {ι : Type*} (B : ℝ) (γ : ι → ℝ) (m : ι → ℕ)
    {z : ℂ}
    (hsumm : Summable (fun i => (m i : ℂ) * (1 / (z - (γ i : ℂ)) + 1 / (γ i : ℂ)))) :
    ((B : ℂ) + ∑' i, (m i : ℂ) * (1 / (z - (γ i : ℂ)) + 1 / (γ i : ℂ))).im =
      -∑' i, (m i : ℝ) * z.im / ‖z - (γ i : ℂ)‖ ^ 2 := by
  have him_sum :
      (∑' i, (m i : ℂ) * (1 / (z - (γ i : ℂ)) + 1 / (γ i : ℂ))).im =
        ∑' i, ((m i : ℂ) * (1 / (z - (γ i : ℂ)) + 1 / (γ i : ℂ))).im :=
    Complex.im_tsum hsumm
  rw [Complex.add_im, Complex.ofReal_im, zero_add, him_sum, ← tsum_neg]
  congr 1
  ext i
  rw [hadamard_term_im]
  ring

/-- Strictly negative imaginary part of any Hadamard logarithmic derivative with real zeros
and at least one zero of positive multiplicity, on the upper half-plane `ℂ_+`. -/
theorem hadamard_logDeriv_im_neg {ι : Type*} (B : ℝ) (γ : ι → ℝ) (m : ι → ℕ)
    (hm : ∃ i₀, 1 ≤ m i₀) {z : ℂ} (hz : 0 < z.im)
    (hsumm : Summable (fun i => (m i : ℂ) * (1 / (z - (γ i : ℂ)) + 1 / (γ i : ℂ)))) :
    ((B : ℂ) + ∑' i, (m i : ℂ) * (1 / (z - (γ i : ℂ)) + 1 / (γ i : ℂ))).im < 0 := by
  have him_summ : Summable (fun i => ((m i : ℂ) * (1 / (z - (γ i : ℂ)) + 1 / (γ i : ℂ))).im) :=
    Complex.imCLM.summable hsumm
  have hpos_summ : Summable (fun i => (m i : ℝ) * z.im / ‖z - (γ i : ℂ)‖ ^ 2) := by
    refine him_summ.neg.congr ?_
    intro i
    rw [hadamard_term_im]
    ring
  have hnonneg : ∀ i, 0 ≤ (m i : ℝ) * z.im / ‖z - (γ i : ℂ)‖ ^ 2 := fun i => by positivity
  obtain ⟨i₀, hi₀⟩ := hm
  have hne0 : z - (γ i₀ : ℂ) ≠ 0 := by
    intro h0
    have him0 : (z - (γ i₀ : ℂ)).im = 0 := by rw [h0]; simp
    simp only [Complex.sub_im, Complex.ofReal_im, sub_zero] at him0
    linarith
  have hi₀_pos : 0 < (m i₀ : ℝ) * z.im / ‖z - (γ i₀ : ℂ)‖ ^ 2 := by
    have hm0 : (0 : ℝ) < (m i₀ : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hi₀)
    have hnorm0 : 0 < ‖z - (γ i₀ : ℂ)‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne0)
    positivity
  have htsum_pos : 0 < ∑' i, (m i : ℝ) * z.im / ‖z - (γ i : ℂ)‖ ^ 2 :=
    hpos_summ.tsum_pos hnonneg i₀ hi₀_pos
  rw [hadamard_logDeriv_im_eq B γ m hsumm]
  linarith

/-- Strict Hermite–Biehler positivity on `ℂ_+` deduced from a convergent real-zero
Hadamard logarithmic derivative representation. -/
theorem strict_hb_of_hadamard_real_zeros {ι : Type*} (ξ : ℂ → ℂ)
    (hξ : schwarzReflect ξ = ξ) (hdiff : Differentiable ℂ ξ)
    (B : ℝ) (γ : ι → ℝ) (m : ι → ℕ) (hm : ∃ i₀, 1 ≤ m i₀)
    {z : ℂ} (hz : 0 < z.im) (hξz : ξ z ≠ 0)
    (hsumm : Summable (fun i => (m i : ℂ) * (1 / (z - (γ i : ℂ)) + 1 / (γ i : ℂ))))
    (hlog : deriv ξ z / ξ z =
      (B : ℂ) + ∑' i, (m i : ℂ) * (1 / (z - (γ i : ℂ)) + 1 / (γ i : ℂ))) :
    ‖schwarzReflect (hbStructure ξ) z‖ < ‖hbStructure ξ z‖ := by
  have him_neg : (deriv ξ z / ξ z).im < 0 := by
    rw [hlog]
    exact hadamard_logDeriv_im_neg B γ m hm hz hsumm
  have hnorm_sq : 0 < ‖hbStructure ξ z‖ ^ 2 - ‖schwarzReflect (hbStructure ξ) z‖ ^ 2 := by
    rw [hbStructure, schwarzReflect_hbStructure hξ hdiff z, hb_normSq_diff_identity_div hξz]
    have hξ_pos : 0 < ‖ξ z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hξz)
    nlinarith
  have hsq_lt : ‖schwarzReflect (hbStructure ξ) z‖ ^ 2 < ‖hbStructure ξ z‖ ^ 2 := by linarith
  exact (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq_lt

/-- Converse characterization of real zeros: if `ξ^# = ξ` is entire and `hbStructure ξ`
satisfies the strict Hermite–Biehler inequality on `ℂ_+`, then every zero of `ξ` is real. -/
theorem real_zeros_of_strict_hb {ξ : ℂ → ℂ} (hξ : schwarzReflect ξ = ξ)
    (hdiff : Differentiable ℂ ξ)
    (hhb : ∀ z : ℂ, 0 < z.im → ‖schwarzReflect (hbStructure ξ) z‖ < ‖hbStructure ξ z‖) :
    ∀ z : ℂ, ξ z = 0 → z.im = 0 := by
  intro z hz
  by_contra him_ne
  rcases lt_or_gt_of_ne him_ne with hneg | hpos
  · have hz_conj : ξ (starRingEnd ℂ z) = 0 := by
      have h1 := congrFun hξ z
      simp only [schwarzReflect_apply] at h1
      have h2 := congrArg (starRingEnd ℂ) h1
      simpa [hz] using h2
    have him_conj : 0 < (starRingEnd ℂ z).im := by
      simp only [Complex.conj_im]
      linarith
    have hlt := hhb (starRingEnd ℂ z) him_conj
    rw [schwarzReflect_hbStructure hξ hdiff (starRingEnd ℂ z)] at hlt
    simp only [hbStructure, hz_conj, zero_add, zero_sub, norm_neg] at hlt
    exact lt_irrefl _ hlt
  · have hlt := hhb z hpos
    rw [schwarzReflect_hbStructure hξ hdiff z] at hlt
    simp only [hbStructure, hz, zero_add, zero_sub, norm_neg] at hlt
    exact lt_irrefl _ hlt

/-! ## 2. de Branges Reproducing Kernel & Strict Phase Monotonicity (Proposition 8.3) -/

/-- Reproducing kernel `K_E(z, w) = (E(z)\overline{E(w)} - E^#(z)\overline{E^#(w)}) / (2πi(\overline{w} - z))`. -/
def deBrangesKernel (E : ℂ → ℂ) (z w : ℂ) : ℂ :=
  (E z * starRingEnd ℂ (E w) - schwarzReflect E z * starRingEnd ℂ (schwarzReflect E w)) /
    (2 * (Real.pi : ℂ) * Complex.I * (starRingEnd ℂ w - z))

/-- Algebraic identity relating the de Branges numerator for `a ± i a'` to the symplectic pairing. -/
theorem deBrangesKernel_alg_identity (a w a' w' : ℂ) :
    (a + Complex.I * a') * starRingEnd ℂ (w + Complex.I * w') -
        (a - Complex.I * a') * starRingEnd ℂ (w - Complex.I * w') =
      2 * Complex.I * (a' * starRingEnd ℂ w - a * starRingEnd ℂ w') := by
  apply Complex.ext <;> simp <;> ring

/-- de Branges reproducing kernel of `hbStructure ξ` in terms of `ξ` and `ξ'` (Proposition 8.3(a)). -/
theorem deBrangesKernel_hbStructure {ξ : ℂ → ℂ} (hξ : schwarzReflect ξ = ξ)
    (hdiff : Differentiable ℂ ξ) (z w : ℂ) :
    deBrangesKernel (hbStructure ξ) z w =
      (ξ z * starRingEnd ℂ (deriv ξ w) - deriv ξ z * starRingEnd ℂ (ξ w)) /
        ((Real.pi : ℂ) * (z - starRingEnd ℂ w)) := by
  rw [deBrangesKernel, hbStructure, hbStructure, schwarzReflect_hbStructure hξ hdiff z,
    schwarzReflect_hbStructure hξ hdiff w, deBrangesKernel_alg_identity]
  by_cases hzw : z = starRingEnd ℂ w
  · subst hzw
    simp
  · have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hsub1 : starRingEnd ℂ w - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hzw)
    have hsub2 : z - starRingEnd ℂ w ≠ 0 := sub_ne_zero.mpr hzw
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    field_simp [hpi, hsub1, hsub2, hI]
    ring

/-- Diagonal value of the de Branges kernel: `K_E(z, z) = (‖E(z)‖^2 - ‖E^#(z)‖^2) / (4π Im z)`. -/
theorem deBrangesKernel_diag_eq (E : ℂ → ℂ) (z : ℂ) :
    deBrangesKernel E z z =
      (((‖E z‖ ^ 2 - ‖schwarzReflect E z‖ ^ 2) / (4 * Real.pi * z.im) : ℝ) : ℂ) := by
  rw [deBrangesKernel]
  have h1 : E z * starRingEnd ℂ (E z) = ((‖E z‖ ^ 2 : ℝ) : ℂ) := by
    rw [← Complex.normSq_eq_norm_sq]
    apply Complex.ext
    · simp [Complex.normSq_apply]
    · simp [Complex.normSq_apply]; ring
  have h2 : schwarzReflect E z * starRingEnd ℂ (schwarzReflect E z) =
      ((‖schwarzReflect E z‖ ^ 2 : ℝ) : ℂ) := by
    rw [← Complex.normSq_eq_norm_sq]
    apply Complex.ext
    · simp [Complex.normSq_apply]
    · simp [Complex.normSq_apply]; ring
  have hden : 2 * (Real.pi : ℂ) * Complex.I * (starRingEnd ℂ z - z) =
      ((4 * Real.pi * z.im : ℝ) : ℂ) := by
    have hconj : starRingEnd ℂ z - z = -2 * Complex.I * (z.im : ℂ) := by
      apply Complex.ext <;> simp
      ring
    rw [hconj]
    calc
      2 * (Real.pi : ℂ) * Complex.I * (-2 * Complex.I * (z.im : ℂ))
          = -4 * (Real.pi : ℂ) * (Complex.I * Complex.I) * (z.im : ℂ) := by ring
      _ = -4 * (Real.pi : ℂ) * (-1) * (z.im : ℂ) := by rw [Complex.I_mul_I]
      _ = ((4 * Real.pi * z.im : ℝ) : ℂ) := by push_cast; ring
  rw [h1, h2, hden]
  push_cast
  rfl

/-- Diagonal positivity of `K_E(z, z)` on `ℂ_+` whenever `‖E^#(z)‖ < ‖E(z)‖`. -/
theorem deBrangesKernel_diag_pos {E : ℂ → ℂ} {z : ℂ} (hz : 0 < z.im)
    (hhb : ‖schwarzReflect E z‖ < ‖E z‖) :
    0 < (‖E z‖ ^ 2 - ‖schwarzReflect E z‖ ^ 2) / (4 * Real.pi * z.im) ∧
      0 < (deBrangesKernel E z z).re := by
  have hsq : ‖schwarzReflect E z‖ ^ 2 < ‖E z‖ ^ 2 :=
    (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hhb
  have hnum : 0 < ‖E z‖ ^ 2 - ‖schwarzReflect E z‖ ^ 2 := sub_pos.mpr hsq
  have hden : 0 < 4 * Real.pi * z.im := mul_pos (mul_pos (by norm_num) Real.pi_pos) hz
  have hpos : 0 < (‖E z‖ ^ 2 - ‖schwarzReflect E z‖ ^ 2) / (4 * Real.pi * z.im) :=
    div_pos hnum hden
  refine ⟨hpos, ?_⟩
  rw [deBrangesKernel_diag_eq, Complex.ofReal_re]
  exact hpos

/-- Algebraic phase-derivative identity off zeros of `A`:
`A^2 / (A^2 + C^2) * (C / A)' = (C' A - A' C) / (A^2 + C^2)`. -/
theorem phase_deriv_quot_identity {A C : ℝ → ℝ} {x A' C' : ℝ}
    (hA : HasDerivAt A A' x) (hC : HasDerivAt C C' x) (hAx : A x ≠ 0) :
    ((A x) ^ 2 / ((A x) ^ 2 + (C x) ^ 2)) * deriv (fun t => C t / A t) x =
      (C' * A x - A' * C x) / ((A x) ^ 2 + (C x) ^ 2) := by
  have hdiv : HasDerivAt (fun t => C t / A t) ((C' * A x - C x * A') / (A x) ^ 2) x :=
    hC.div hA hAx
  rw [hdiv.deriv]
  have hsum_ne : (A x) ^ 2 + (C x) ^ 2 ≠ 0 := by positivity
  have hAx_sq : (A x) ^ 2 ≠ 0 := pow_ne_zero 2 hAx
  field_simp [hsum_ne, hAx_sq]

/-- Polar-representation phase-derivative formula valid both on and off zeros of `A`:
when `A = r cos φ` and `C = r sin φ` with `r(x) ≠ 0`, `(C' A - A' C)/(A^2 + C^2) = φ'(x)`. -/
theorem phase_deriv_polar_eq {A C r φ : ℝ → ℝ} {x A' C' r' φ' : ℝ}
    (hr : HasDerivAt r r' x) (hφ : HasDerivAt φ φ' x)
    (hA_eq : A = fun t => r t * Real.cos (φ t))
    (hC_eq : C = fun t => r t * Real.sin (φ t))
    (hA : HasDerivAt A A' x) (hC : HasDerivAt C C' x) (hrx : r x ≠ 0) :
    (C' * A x - A' * C x) / ((A x) ^ 2 + (C x) ^ 2) = φ' := by
  have hcos : HasDerivAt (fun t => Real.cos (φ t)) (-Real.sin (φ x) * φ') x := by
    simpa [Function.comp_def, mul_comm] using (Real.hasDerivAt_cos (φ x)).comp x hφ
  have hsin : HasDerivAt (fun t => Real.sin (φ t)) (Real.cos (φ x) * φ') x := by
    simpa [Function.comp_def] using (Real.hasDerivAt_sin (φ x)).comp x hφ
  have hA_calc : HasDerivAt A (r' * Real.cos (φ x) + r x * (-Real.sin (φ x) * φ')) x := by
    rw [hA_eq]
    exact hr.mul hcos
  have hC_calc : HasDerivAt C (r' * Real.sin (φ x) + r x * (Real.cos (φ x) * φ')) x := by
    rw [hC_eq]
    exact hr.mul hsin
  have hA'_eq : A' = r' * Real.cos (φ x) + r x * (-Real.sin (φ x) * φ') := hA.unique hA_calc
  have hC'_eq : C' = r' * Real.sin (φ x) + r x * (Real.cos (φ x) * φ') := hC.unique hC_calc
  rw [hA'_eq, hC'_eq, hA_eq, hC_eq]
  have htrig : Real.cos (φ x) ^ 2 + Real.sin (φ x) ^ 2 = 1 := Real.cos_sq_add_sin_sq (φ x)
  have hden : (r x * Real.cos (φ x)) ^ 2 + (r x * Real.sin (φ x)) ^ 2 = (r x) ^ 2 := by
    calc
      (r x * Real.cos (φ x)) ^ 2 + (r x * Real.sin (φ x)) ^ 2
          = (r x) ^ 2 * (Real.cos (φ x) ^ 2 + Real.sin (φ x) ^ 2) := by ring
      _ = (r x) ^ 2 := by rw [htrig, mul_one]
  have hnum :
      (r' * Real.sin (φ x) + r x * (Real.cos (φ x) * φ')) * (r x * Real.cos (φ x)) -
          (r' * Real.cos (φ x) + r x * (-Real.sin (φ x) * φ')) * (r x * Real.sin (φ x)) =
        (r x) ^ 2 * φ' := by
    calc
      (r' * Real.sin (φ x) + r x * (Real.cos (φ x) * φ')) * (r x * Real.cos (φ x)) -
            (r' * Real.cos (φ x) + r x * (-Real.sin (φ x) * φ')) * (r x * Real.sin (φ x))
          = (r x) ^ 2 * (Real.cos (φ x) ^ 2 + Real.sin (φ x) ^ 2) * φ' := by ring
      _ = (r x) ^ 2 * φ' := by rw [htrig, mul_one]
  rw [hden, hnum]
  have hrx_sq : (r x) ^ 2 ≠ 0 := pow_ne_zero 2 hrx
  field_simp [hrx_sq]

/-- Off-zero formula equating `(ξ'^2 - ξ ξ'') / (ξ^2 + ξ'^2)` to `-(ξ'/ξ)' * ξ^2 / (ξ^2 + ξ'^2)`. -/
theorem phase_deriv_off_zeros_eq {ξ : ℝ → ℝ} {x : ℝ}
    (hξ1 : HasDerivAt ξ (deriv ξ x) x) (hξ2 : HasDerivAt (deriv ξ) (deriv (deriv ξ) x) x)
    (hx : ξ x ≠ 0) :
    ((deriv ξ x) ^ 2 - ξ x * deriv (deriv ξ) x) / ((ξ x) ^ 2 + (deriv ξ x) ^ 2) =
      ((ξ x) ^ 2 / ((ξ x) ^ 2 + (deriv ξ x) ^ 2)) * (-deriv (fun t => deriv ξ t / ξ t) x) := by
  have hlog : HasDerivAt (fun t => deriv ξ t / ξ t)
      ((deriv (deriv ξ) x * ξ x - deriv ξ x * deriv ξ x) / (ξ x) ^ 2) x :=
    hξ2.div hξ1 hx
  rw [hlog.deriv]
  have hsum_ne : (ξ x) ^ 2 + (deriv ξ x) ^ 2 ≠ 0 := by positivity
  have hx_sq : (ξ x) ^ 2 ≠ 0 := pow_ne_zero 2 hx
  field_simp [hsum_ne, hx_sq]
  ring

/-- Positivity of the de Branges phase derivative off zeros when `-(ξ'/ξ)'` is a convergent
positive sum `∑ m(γ) / (x - γ)^2`. -/
theorem phase_deriv_off_zeros_pos {ι : Type*} (ξ_x ξ'_x : ℝ) (hξ : ξ_x ≠ 0)
    (γ : ι → ℝ) (m : ι → ℕ) (hm : ∃ i₀, 1 ≤ m i₀) {x : ℝ} (hx : ∀ i, x ≠ γ i)
    (hsumm : Summable (fun i => (m i : ℝ) / (x - γ i) ^ 2)) :
    0 < (ξ_x ^ 2 / (ξ_x ^ 2 + ξ'_x ^ 2)) * ∑' i, (m i : ℝ) / (x - γ i) ^ 2 := by
  have hnonneg : ∀ i, 0 ≤ (m i : ℝ) / (x - γ i) ^ 2 := fun i => by positivity
  obtain ⟨i₀, hi₀⟩ := hm
  have hterm_pos : 0 < (m i₀ : ℝ) / (x - γ i₀) ^ 2 := by
    have hm0 : (0 : ℝ) < (m i₀ : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hi₀)
    have hsq0 : 0 < (x - γ i₀) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr (hx i₀))
    exact div_pos hm0 hsq0
  have htsum_pos : 0 < ∑' i, (m i : ℝ) / (x - γ i) ^ 2 :=
    hsumm.tsum_pos hnonneg i₀ hterm_pos
  have hpref_pos : 0 < ξ_x ^ 2 / (ξ_x ^ 2 + ξ'_x ^ 2) := by positivity
  exact mul_pos hpref_pos htsum_pos

/-- Termwise derivative of a finite truncated Hadamard logarithmic derivative along `ℝ` off zeros. -/
theorem hasDerivAt_finite_neg_logDeriv {ι : Type*} (s : Finset ι) (B : ℝ)
    (γ : ι → ℝ) (m : ι → ℕ) {x : ℝ} (hx : ∀ i ∈ s, x ≠ γ i) :
    HasDerivAt (fun t => -(B + ∑ i ∈ s, (m i : ℝ) * (1 / (t - γ i) + 1 / γ i)))
      (∑ i ∈ s, (m i : ℝ) / (x - γ i) ^ 2) x := by
  have hterm : ∀ i ∈ s, HasDerivAt (fun t => (m i : ℝ) * (1 / (t - γ i) + 1 / γ i))
      (-(m i : ℝ) / (x - γ i) ^ 2) x := by
    intro i hi
    have hne : x - γ i ≠ 0 := sub_ne_zero.mpr (hx i hi)
    have hsub : HasDerivAt (fun t => t - γ i) 1 x := (hasDerivAt_id x).sub_const (γ i)
    have hinv : HasDerivAt (fun t => 1 / (t - γ i)) (-(1 : ℝ) / (x - γ i) ^ 2) x := by
      have hdiv := (hasDerivAt_const x (1 : ℝ)).fun_div hsub hne
      simpa using hdiv
    have hadd : HasDerivAt (fun t => 1 / (t - γ i) + 1 / γ i) (-(1 : ℝ) / (x - γ i) ^ 2) x :=
      hinv.add_const (1 / γ i)
    convert hadd.const_mul (m i : ℝ) using 1
    ring
  have hsum : HasDerivAt (fun t => B + ∑ i ∈ s, (m i : ℝ) * (1 / (t - γ i) + 1 / γ i))
      (∑ i ∈ s, -(m i : ℝ) / (x - γ i) ^ 2) x := by
    simpa using (hasDerivAt_const x B).fun_add (HasDerivAt.fun_sum hterm)
  convert hsum.neg using 1
  simp [neg_div, Finset.sum_neg_distrib]

/-- Exact phase-derivative value `1 / m > 0` at a zero `γ` of `A` where `C(γ) = -m A'(γ)`
(Proposition 8.3(b)). -/
theorem phase_deriv_at_zero {A C : ℝ → ℝ} {γ A' C' : ℝ} {m : ℕ}
    (hA0 : A γ = 0) (hA' : A' ≠ 0) (hm : 1 ≤ m) (hC0 : C γ = -(m : ℝ) * A') :
    (C' * A γ - A' * C γ) / (A γ ^ 2 + C γ ^ 2) =
        (m : ℝ) * A' ^ 2 / ((m : ℝ) ^ 2 * A' ^ 2) ∧
      (m : ℝ) * A' ^ 2 / ((m : ℝ) ^ 2 * A' ^ 2) = 1 / (m : ℝ) ∧
      0 < (1 : ℝ) / (m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hm)
  have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
  have hA'_sq : A' ^ 2 ≠ 0 := pow_ne_zero 2 hA'
  refine ⟨?_, ?_, div_pos one_pos hm_pos⟩
  · rw [hA0, hC0]
    ring
  · field_simp [hm_ne, hA'_sq]

/-- Local factorization derivation of `φ'_{red}(γ) = 1 / m > 0` at a zero `γ` of multiplicity `m`. -/
theorem phase_deriv_at_zero_of_factorization {A C h g q g' : ℝ → ℝ} {γ C' : ℝ} {m : ℕ}
    (hm : 1 ≤ m) (hA_eq : A = fun x => (x - γ) * h x)
    (hh : ContinuousAt h γ) (hh_ne : h γ ≠ 0) (hq_ne : q γ ≠ 0)
    (hfactor : g γ = q γ * h γ)
    (hC_eq : C = fun x => -((m : ℝ) * g x + (x - γ) * g' x) / q x) :
    (C' * A γ - deriv A γ * C γ) / (A γ ^ 2 + C γ ^ 2) = 1 / (m : ℝ) ∧
      0 < (1 : ℝ) / (m : ℝ) := by
  have hA0 : A γ = 0 := by simp [hA_eq]
  have hA_hasDeriv : HasDerivAt A (h γ) γ := by
    rw [hA_eq, hasDerivAt_iff_tendsto_slope]
    have htend : Filter.Tendsto (fun x => h x) (nhdsWithin γ {γ}ᶜ) (nhds (h γ)) :=
      hh.continuousWithinAt
    refine htend.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx' : x - γ ≠ 0 := sub_ne_zero.mpr (Set.mem_compl_singleton_iff.mp hx)
    simp [slope, vsub_eq_sub, smul_eq_mul, hx']
  have hA'_eq : deriv A γ = h γ := hA_hasDeriv.deriv
  have hC0 : C γ = -(m : ℝ) * deriv A γ := by
    rw [hA'_eq, hC_eq]
    simp only [sub_self, zero_mul, add_zero]
    rw [hfactor]
    field_simp [hq_ne]
  have res := phase_deriv_at_zero (C' := C') hA0 (by rwa [hA'_eq]) hm hC0
  exact ⟨res.1.trans res.2.1, res.2.2⟩

/-! ## 3. Canonical Systems Symplectic Lagrange Identity & Real/Complex Parity (Lemma 9.1 & Theorem 9.2(3)) -/

section CanonicalSystems

open scoped Matrix.Norms.Elementwise

/-- Canonical `2 × 2` real symplectic matrix on `ℂ`. -/
abbrev canonicalJ : Matrix (Fin 2) (Fin 2) ℂ := J₂ℂ

/-- Canonical parity involution matrix `σ_z` on `ℂ`. -/
abbrev paritySigmaℂ : Matrix (Fin 2) (Fin 2) ℂ := σzℂ

/-- Liouville trace vanishing: `tr(J₂ * M) = 0` for any symmetric `2 × 2` real matrix `M`. -/
theorem J₂_mul_symm_trace_eq_zero {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : Mᵀ = M) :
    Matrix.trace (J₂ * M) = 0 := by
  have h10 : M 1 0 = M 0 1 := by
    have := congr_fun (congr_fun hM 0) 1
    simpa [Matrix.transpose_apply] using this
  rw [Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply, Matrix.diag_apply,
    Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  simp [J₂, h10]

/-- Pointwise trace vanishing `tr(J₂ * M(t)) = 0` along a symmetric Hamiltonian `M`. -/
theorem J₂_mul_symm_trace_eq_zero_at {M : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hM : ∀ t, (M t)ᵀ = M t) (t : ℝ) :
    Matrix.trace (J₂ * M t) = 0 :=
  J₂_mul_symm_trace_eq_zero (hM t)

private def entryCLM {m n : Type*} [Fintype m] [Fintype n] (i : m) (j : n) :
    Matrix m n ℂ →L[ℝ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun A => A i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 (fun A => by
      change ‖A i j‖ ≤ 1 * ‖A‖
      rw [one_mul]
      exact Matrix.norm_entry_le_entrywise_sup_norm A)

private def ofCLM {m n : Type*} [Fintype m] [Fintype n] :
    (m → n → ℂ) →L[ℝ] Matrix m n ℂ :=
  LinearMap.mkContinuous
    { toFun := Matrix.of
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 (fun f => by
      change ‖Matrix.of f‖ ≤ 1 * ‖f‖
      rw [one_mul, Matrix.norm_def]
      exact le_rfl)

private theorem hasDerivAt_matrix_entry {m n : Type*} [Fintype m] [Fintype n]
    {f : ℝ → Matrix m n ℂ} {f' : Matrix m n ℂ} {t : ℝ}
    (hf : HasDerivAt f f' t) (i : m) (j : n) :
    HasDerivAt (fun s => f s i j) (f' i j) t :=
  (entryCLM i j).hasFDerivAt.comp_hasDerivAt t hf

private theorem hasDerivAt_of_entries {m n : Type*} [Fintype m] [Fintype n]
    {f : ℝ → Matrix m n ℂ} {f' : Matrix m n ℂ} {t : ℝ}
    (hf : ∀ i j, HasDerivAt (fun s => f s i j) (f' i j) t) :
    HasDerivAt f f' t := by
  have hpi : HasDerivAt (fun s i j => f s i j) (fun i j => f' i j) t :=
    hasDerivAt_pi.mpr (fun i => hasDerivAt_pi.mpr (fun j => hf i j))
  exact ofCLM.hasFDerivAt.comp_hasDerivAt t hpi

private theorem hasDerivAt_matrix_conjTranspose {m n : Type*} [Fintype m] [Fintype n]
    {f : ℝ → Matrix m n ℂ} {f' : Matrix m n ℂ} {t : ℝ}
    (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s => (f s)ᴴ) f'ᴴ t := by
  refine hasDerivAt_of_entries (fun i j => ?_)
  simpa [Matrix.conjTranspose_apply] using (hasDerivAt_matrix_entry hf j i).star

private theorem hasDerivAt_matrix_mul {l m n : Type*} [Fintype l] [Fintype m] [Fintype n]
    {f : ℝ → Matrix l m ℂ} {g : ℝ → Matrix m n ℂ}
    {f' : Matrix l m ℂ} {g' : Matrix m n ℂ} {t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s => f s * g s) (f' * g t + f t * g') t := by
  refine hasDerivAt_of_entries (fun i j => ?_)
  have hsum : HasDerivAt (fun s => ∑ k : m, f s i k * g s k j)
      (∑ k : m, (f' i k * g t k j + f t i k * g' k j)) t := by
    refine HasDerivAt.fun_sum ?_
    intro k _
    exact (hasDerivAt_matrix_entry hf i k).mul (hasDerivAt_matrix_entry hg k j)
  simpa [Matrix.mul_apply, Matrix.add_apply, Finset.sum_add_distrib] using hsum

private theorem hasDerivAt_matrix_mul_const {l m n : Type*} [Fintype l] [Fintype m] [Fintype n]
    {f : ℝ → Matrix l m ℂ} {f' : Matrix l m ℂ} {t : ℝ}
    (hf : HasDerivAt f f' t) (C : Matrix m n ℂ) :
    HasDerivAt (fun s => f s * C) (f' * C) t := by
  simpa using hasDerivAt_matrix_mul hf (hasDerivAt_const t C)

/-- Symplectic Lagrange derivative identity for canonical systems `Y'(t, u) = u J₂ M(t) Y(t, u)`
(Lemma 9.1(2)). -/
theorem symplectic_lagrange_deriv (M : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (hM : ∀ t, (M t)ᵀ = M t) (Y : ℝ → ℂ → Matrix (Fin 2) (Fin 2) ℂ)
    (t : ℝ) (w z : ℂ)
    (hw : HasDerivAt (fun s => Y s w) (w • (J₂ℂ * (M t).map ((↑) : ℝ → ℂ) * Y t w)) t)
    (hz : HasDerivAt (fun s => Y s z) (z • (J₂ℂ * (M t).map ((↑) : ℝ → ℂ) * Y t z)) t) :
    HasDerivAt (fun s => (Y s w)ᴴ * J₂ℂ * Y s z)
      ((starRingEnd ℂ w - z) • ((Y t w)ᴴ * (M t).map ((↑) : ℝ → ℂ) * Y t z)) t := by
  let Mℂ : Matrix (Fin 2) (Fin 2) ℂ := (M t).map ((↑) : ℝ → ℂ)
  have hMℂ : Mℂᴴ = Mℂ := by
    ext i j
    have hij : M t j i = M t i j := by
      have := congr_fun (congr_fun (hM t) j) i
      simpa [Matrix.transpose_apply] using this.symm
    simp [Mℂ, Matrix.conjTranspose_apply, hij]
  have hw_star : HasDerivAt (fun s => (Y s w)ᴴ) ((w • (J₂ℂ * Mℂ * Y t w))ᴴ) t :=
    hasDerivAt_matrix_conjTranspose hw
  have hleft : HasDerivAt (fun s => (Y s w)ᴴ * J₂ℂ)
      ((w • (J₂ℂ * Mℂ * Y t w))ᴴ * J₂ℂ) t :=
    hasDerivAt_matrix_mul_const hw_star J₂ℂ
  have hprod : HasDerivAt (fun s => (Y s w)ᴴ * J₂ℂ * Y s z)
      (((w • (J₂ℂ * Mℂ * Y t w))ᴴ * J₂ℂ) * Y t z +
        ((Y t w)ᴴ * J₂ℂ) * (z • (J₂ℂ * Mℂ * Y t z))) t :=
    hasDerivAt_matrix_mul hleft hz
  convert hprod using 1
  have hterm1 : ((w • (J₂ℂ * Mℂ * Y t w))ᴴ * J₂ℂ) * Y t z =
      starRingEnd ℂ w • ((Y t w)ᴴ * Mℂ * Y t z) := by
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      hMℂ, J₂ℂ_conjTranspose, Matrix.smul_mul, Matrix.smul_mul]
    congr 1
    simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc J₂ℂ J₂ℂ, J₂ℂ_sq]
    simp
  have hterm2 : ((Y t w)ᴴ * J₂ℂ) * (z • (J₂ℂ * Mℂ * Y t z)) =
      (-z) • ((Y t w)ᴴ * Mℂ * Y t z) := by
    rw [Matrix.mul_smul, neg_smul, ← smul_neg]
    congr 1
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc J₂ℂ J₂ℂ, J₂ℂ_sq]
    simp
  rw [hterm1, hterm2, sub_eq_add_neg, add_smul]

/-- Symplectic pairing invariance `Y(t, conj z)^* J₂ Y(t, z) = J₂` for canonical systems
with `Y(0, u) = I₂` (Lemma 9.1(1)). -/
theorem symplectic_pairing_invariant (M : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (hM : ∀ t, (M t)ᵀ = M t) (Y : ℝ → ℂ → Matrix (Fin 2) (Fin 2) ℂ)
    (hODE : ∀ t u, HasDerivAt (fun s => Y s u) (u • (J₂ℂ * (M t).map ((↑) : ℝ → ℂ) * Y t u)) t)
    (hY0 : ∀ u, Y 0 u = 1) (t : ℝ) (z : ℂ) :
    (Y t (starRingEnd ℂ z))ᴴ * J₂ℂ * Y t z = J₂ℂ := by
  let F : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun s => (Y s (starRingEnd ℂ z))ᴴ * J₂ℂ * Y s z
  have hderiv0 : ∀ s : ℝ, HasDerivAt F 0 s := by
    intro s
    have hL := symplectic_lagrange_deriv M hM Y s (starRingEnd ℂ z) z (hODE s _) (hODE s z)
    simpa [F] using hL
  have hdiff : Differentiable ℝ F := fun s => (hderiv0 s).differentiableAt
  have hzero : ∀ s : ℝ, deriv F s = 0 := fun s => (hderiv0 s).deriv
  have hconst : F t = F 0 := is_const_of_deriv_eq_zero hdiff hzero t 0
  simpa [F, hY0] using hconst

/-- Real-character diagonal Hamiltonian characterization (Theorem 9.2(3)):
`σ_z M σ_z = M` iff `M` is diagonal (`M 0 1 = 0 ∧ M 1 0 = 0`). -/
theorem σz_conj_symm_iff_diag (M : Matrix (Fin 2) (Fin 2) ℝ) :
    σz * M * σz = M ↔ M 0 1 = 0 ∧ M 1 0 = 0 := by
  constructor
  · intro h
    have h01 : (σz * M * σz) 0 1 = M 0 1 := congr_fun (congr_fun h 0) 1
    have h10 : (σz * M * σz) 1 0 = M 1 0 := congr_fun (congr_fun h 1) 0
    rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Matrix.mul_apply,
      Fin.sum_univ_two, Fin.sum_univ_two] at h01 h10
    simp only [σz, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h01 h10
    constructor <;> linarith
  · rintro ⟨h01, h10⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      · rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Matrix.mul_apply,
          Fin.sum_univ_two, Fin.sum_univ_two]
        simp [σz, h01, h10]

/-- Complexified diagonal Hamiltonian characterization `σ_zℂ M σ_zℂ = M ↔ M 0 1 = 0 ∧ M 1 0 = 0`. -/
theorem σzℂ_conj_symm_iff_diag (M : Matrix (Fin 2) (Fin 2) ℂ) :
    σzℂ * M * σzℂ = M ↔ M 0 1 = 0 ∧ M 1 0 = 0 := by
  constructor
  · intro h
    have h01 : (σzℂ * M * σzℂ) 0 1 = M 0 1 := congr_fun (congr_fun h 0) 1
    have h10 : (σzℂ * M * σzℂ) 1 0 = M 1 0 := congr_fun (congr_fun h 1) 0
    rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Matrix.mul_apply,
      Fin.sum_univ_two, Fin.sum_univ_two] at h01 h10
    simp only [σzℂ, σz, Matrix.map_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_one, Complex.ofReal_neg,
      Complex.ofReal_zero] at h01 h10
    constructor
    · have : -M 0 1 = M 0 1 := by simpa using h01
      exact CharZero.eq_neg_self_iff.mp this.symm
    · have : -M 1 0 = M 1 0 := by simpa using h10
      exact CharZero.eq_neg_self_iff.mp this.symm
  · rintro ⟨h01, h10⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      · rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Matrix.mul_apply,
          Fin.sum_univ_two, Fin.sum_univ_two]
        simp [σzℂ, σz, h01, h10]

end CanonicalSystems

/-! ## 4. Suzuki Meromorphic Inner Function Theorem (Theorem 9.3) -/

/-- Upper-half-plane elementary Blaschke factor `(z - i ω - γ) / (z + i ω - γ)`
associated with real zero `γ` and vertical shift `ω > 0`. -/
def blaschkeFactor (ω γ : ℝ) (z : ℂ) : ℂ :=
  (z - Complex.I * ω - γ) / (z + Complex.I * ω - γ)

/-- Nonvanishing of the Blaschke denominator `z + i ω - γ` on `{Im z ≥ 0}` for `ω > 0`. -/
theorem blaschkeFactor_den_ne_zero {ω : ℝ} (hω : 0 < ω) (γ : ℝ)
    {z : ℂ} (hz : 0 ≤ z.im) :
    z + Complex.I * (ω : ℂ) - (γ : ℂ) ≠ 0 := by
  intro h0
  have him : (z + Complex.I * (ω : ℂ) - (γ : ℂ)).im = 0 := by rw [h0]; simp
  simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, one_mul, zero_add, sub_zero] at him
  linarith

/-- Strict contraction `‖blaschkeFactor ω γ z‖ < 1` on `ℂ_+` for `ω > 0` (Theorem 9.3(2)). -/
theorem blaschkeFactor_norm_lt_one {ω : ℝ} (hω : 0 < ω) (γ : ℝ)
    {z : ℂ} (hz : 0 < z.im) :
    ‖blaschkeFactor ω γ z‖ < 1 := by
  have hden_ne : z + Complex.I * (ω : ℂ) - (γ : ℂ) ≠ 0 :=
    blaschkeFactor_den_ne_zero hω γ (le_of_lt hz)
  have hden_pos : 0 < ‖z + Complex.I * (ω : ℂ) - (γ : ℂ)‖ := norm_pos_iff.mpr hden_ne
  rw [blaschkeFactor, norm_div, div_lt_one hden_pos]
  rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
    ← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im]
  nlinarith

/-- Boundary unimodularity `‖blaschkeFactor ω γ x‖ = 1` on `ℝ` for `ω > 0` (Theorem 9.3(3)). -/
theorem blaschkeFactor_norm_eq_one_real {ω : ℝ} (hω : 0 < ω) (γ x : ℝ) :
    ‖blaschkeFactor ω γ (x : ℂ)‖ = 1 := by
  have hden_ne : (x : ℂ) + Complex.I * (ω : ℂ) - (γ : ℂ) ≠ 0 :=
    blaschkeFactor_den_ne_zero hω γ (by simp)
  have hconj : starRingEnd ℂ ((x : ℂ) + Complex.I * (ω : ℂ) - (γ : ℂ)) =
      (x : ℂ) - Complex.I * (ω : ℂ) - (γ : ℂ) := by
    simp [sub_eq_add_neg]
  rw [blaschkeFactor, ← hconj, norm_div, Complex.norm_conj, div_self (norm_ne_zero_iff.mpr hden_ne)]

/-- Finite Suzuki Blaschke product with constant exponential phase `exp(-2 i ω B)`. -/
def suzukiFiniteProd {ι : Type*} (ω B : ℝ) (γ : ι → ℝ) (m : ι → ℕ) (s : Finset ι)
    (z : ℂ) : ℂ :=
  Complex.exp (-2 * Complex.I * ω * B) * ∏ i ∈ s, blaschkeFactor ω (γ i) z ^ m i

/-- Finite Suzuki meromorphic inner function property: strict contraction on `ℂ_+` and
unit modulus on `ℝ` (Theorem 9.3(2)–(3) for finite products). -/
theorem finite_suzuki_prod_inner {ι : Type*} {ω : ℝ} (hω : 0 < ω) (B : ℝ)
    (γ : ι → ℝ) (m : ι → ℕ) (s : Finset ι) (hm : ∃ i ∈ s, 1 ≤ m i) :
    (∀ z : ℂ, 0 < z.im → ‖suzukiFiniteProd ω B γ m s z‖ < 1) ∧
      (∀ x : ℝ, ‖suzukiFiniteProd ω B γ m s (x : ℂ)‖ = 1) := by
  classical
  have hexp : ‖Complex.exp (-2 * Complex.I * (ω : ℂ) * (B : ℂ))‖ = 1 := by
    have harg : (-2 * Complex.I * (ω : ℂ) * (B : ℂ)) = (((-2 * ω * B : ℝ) : ℂ) * Complex.I) := by
      push_cast
      ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  constructor
  · intro z hz
    rw [suzukiFiniteProd, norm_mul, hexp, one_mul, norm_prod]
    obtain ⟨i₀, hi₀, hm₀⟩ := hm
    rw [← Finset.mul_prod_erase s (fun i => ‖blaschkeFactor ω (γ i) z ^ m i‖) hi₀]
    have hfactor_le : ∀ i, ‖blaschkeFactor ω (γ i) z ^ m i‖ ≤ 1 := fun i => by
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) (le_of_lt (blaschkeFactor_norm_lt_one hω (γ i) hz))
    have hrest_le : ∏ i ∈ s.erase i₀, ‖blaschkeFactor ω (γ i) z ^ m i‖ ≤ 1 :=
      Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => hfactor_le i)
    have hi₀_lt : ‖blaschkeFactor ω (γ i₀) z ^ m i₀‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) (blaschkeFactor_norm_lt_one hω (γ i₀) hz)
        (Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one hm₀))
    calc
      ‖blaschkeFactor ω (γ i₀) z ^ m i₀‖ *
          ∏ i ∈ s.erase i₀, ‖blaschkeFactor ω (γ i) z ^ m i‖
          ≤ ‖blaschkeFactor ω (γ i₀) z ^ m i₀‖ * 1 :=
            mul_le_mul_of_nonneg_left hrest_le (norm_nonneg _)
      _ = ‖blaschkeFactor ω (γ i₀) z ^ m i₀‖ := mul_one _
      _ < 1 := hi₀_lt
  · intro x
    rw [suzukiFiniteProd, norm_mul, hexp, one_mul, norm_prod]
    refine Finset.prod_eq_one ?_
    intro i _
    rw [norm_pow, blaschkeFactor_norm_eq_one_real hω (γ i) x, one_pow]

/-- Boundary phase derivative formula for each Blaschke factor on `ℝ` (Theorem 9.3(3)):
`Re(-i (1/(x - γ - iω) - 1/(x - γ + iω))) = 2ω / ((x - γ)^2 + ω^2) > 0`. -/
theorem blaschkeFactor_boundary_phase_deriv {ω : ℝ} (hω : 0 < ω) (γ x : ℝ) :
    (-Complex.I *
        (1 / ((x : ℂ) - γ - Complex.I * ω) - 1 / ((x : ℂ) - γ + Complex.I * ω))).re =
        2 * ω / ((x - γ) ^ 2 + ω ^ 2) ∧
      0 < 2 * ω / ((x - γ) ^ 2 + ω ^ 2) := by
  have hu : (x : ℂ) - γ - Complex.I * ω ≠ 0 := by
    intro h0
    have him : ((x : ℂ) - γ - Complex.I * ω).im = 0 := by rw [h0]; simp
    simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, mul_zero, one_mul, zero_add, sub_self, zero_sub] at him
    linarith
  have hv : (x : ℂ) - γ + Complex.I * ω ≠ 0 := by
    intro h0
    have him : ((x : ℂ) - γ + Complex.I * ω).im = 0 := by rw [h0]; simp
    simp only [Complex.add_im, Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, mul_zero, one_mul, zero_add, sub_self] at him
    linarith
  have hden_real : 0 < (x - γ) ^ 2 + ω ^ 2 := by positivity
  have huv : ((x : ℂ) - γ - Complex.I * ω) * ((x : ℂ) - γ + Complex.I * ω) =
      (((x - γ) ^ 2 + ω ^ 2 : ℝ) : ℂ) := by
    apply Complex.ext
    · simp [sq]
    · simp [sq]; ring
  have halg : -Complex.I *
      (1 / ((x : ℂ) - γ - Complex.I * ω) - 1 / ((x : ℂ) - γ + Complex.I * ω)) =
      (((2 * ω / ((x - γ) ^ 2 + ω ^ 2) : ℝ) : ℂ)) := by
    have hdiff : 1 / ((x : ℂ) - γ - Complex.I * ω) - 1 / ((x : ℂ) - γ + Complex.I * ω) =
        (2 * Complex.I * ω) / (((x - γ) ^ 2 + ω ^ 2 : ℝ) : ℂ) := by
      rw [← huv]
      field_simp [hu, hv]
      ring
    rw [hdiff, ← mul_div_assoc]
    have hI : -Complex.I * (2 * Complex.I * (ω : ℂ)) = ((2 * ω : ℝ) : ℂ) := by
      apply Complex.ext <;> simp
    rw [hI]
    push_cast
    rfl
  constructor
  · rw [halg, Complex.ofReal_re]
  · exact div_pos (mul_pos two_pos hω) hden_real

/-- Exact logarithmic derivative of `blaschkeFactor ω γ` at any real point `x` for `ω > 0`. -/
theorem blaschkeFactor_logDeriv_real {ω : ℝ} (hω : 0 < ω) (γ x : ℝ) :
    deriv (blaschkeFactor ω γ) (x : ℂ) / blaschkeFactor ω γ (x : ℂ) =
      1 / ((x : ℂ) - γ - Complex.I * ω) - 1 / ((x : ℂ) - γ + Complex.I * ω) := by
  have hu_ne : (x : ℂ) - Complex.I * ω - (γ : ℂ) ≠ 0 := by
    intro h0
    have him : ((x : ℂ) - Complex.I * ω - (γ : ℂ)).im = 0 := by rw [h0]; simp
    simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, mul_zero, one_mul, zero_add, zero_sub, sub_zero] at him
    linarith
  have hv_ne : (x : ℂ) + Complex.I * ω - (γ : ℂ) ≠ 0 :=
    blaschkeFactor_den_ne_zero hω γ (by simp)
  have hu : HasDerivAt (fun z : ℂ => z - Complex.I * (ω : ℂ) - (γ : ℂ)) 1 (x : ℂ) :=
    ((hasDerivAt_id (x : ℂ)).sub_const (Complex.I * (ω : ℂ))).sub_const (γ : ℂ)
  have hv : HasDerivAt (fun z : ℂ => z + Complex.I * (ω : ℂ) - (γ : ℂ)) 1 (x : ℂ) :=
    ((hasDerivAt_id (x : ℂ)).add_const (Complex.I * (ω : ℂ))).sub_const (γ : ℂ)
  have hdiv : HasDerivAt (blaschkeFactor ω γ)
      ((1 * ((x : ℂ) + Complex.I * ω - (γ : ℂ)) - ((x : ℂ) - Complex.I * ω - (γ : ℂ)) * 1) /
        ((x : ℂ) + Complex.I * ω - (γ : ℂ)) ^ 2) (x : ℂ) :=
    hu.div hv hv_ne
  rw [hdiv.deriv, blaschkeFactor]
  have hu_eq : (x : ℂ) - (γ : ℂ) - Complex.I * ω = (x : ℂ) - Complex.I * ω - (γ : ℂ) := by ring
  have hv_eq : (x : ℂ) - (γ : ℂ) + Complex.I * ω = (x : ℂ) + Complex.I * ω - (γ : ℂ) := by ring
  rw [hu_eq, hv_eq]
  field_simp [hu_ne, hv_ne]

/-- Combined boundary phase derivative positivity for `blaschkeFactor ω γ` at `x ∈ ℝ`. -/
theorem blaschkeFactor_real_deriv_phase_pos {ω : ℝ} (hω : 0 < ω) (γ x : ℝ) :
    (-Complex.I * (deriv (blaschkeFactor ω γ) (x : ℂ) / blaschkeFactor ω γ (x : ℂ))).re =
        2 * ω / ((x - γ) ^ 2 + ω ^ 2) ∧
      0 < (-Complex.I * (deriv (blaschkeFactor ω γ) (x : ℂ) / blaschkeFactor ω γ (x : ℂ))).re := by
  rw [blaschkeFactor_logDeriv_real hω γ x]
  have h := blaschkeFactor_boundary_phase_deriv hω γ x
  exact ⟨h.1, h.1.symm ▸ h.2⟩

/-! ## 5. Suzuki Jensen–Bessel Trace-Power & Finite Simplicity Window Certificate (Theorem 10.5) -/

/-- Suzuki Jensen–Bessel even trace-power inequality (Theorem 10.5(2)):
for row-stochastic, column-sub-stochastic nonnegative overlap weights `p(j, a)`,
any compressed eigenvalues `λ(j) = ∑ a, μ(a) * p(j, a)` satisfy
`∑ j, λ(j)^(2k) ≤ ∑ a, μ(a)^(2k)`, valid for indefinite eigenvalues `μ : A → ℝ`. -/
theorem jensen_bessel_even_power_trace {J A : Type*} [Fintype J] [Fintype A]
    (p : J → A → ℝ) (hp_nonneg : ∀ j a, 0 ≤ p j a)
    (hp_row : ∀ j, ∑ a : A, p j a = 1) (hp_col : ∀ a, ∑ j : J, p j a ≤ 1)
    (μ : A → ℝ) (k : ℕ) :
    ∑ j : J, (∑ a : A, μ a * p j a) ^ (2 * k) ≤ ∑ a : A, (μ a) ^ (2 * k) := by
  have hconv : ConvexOn ℝ Set.univ (fun x : ℝ => x ^ (2 * k)) :=
    (even_two_mul k).convexOn_pow
  have hjensen : ∀ j : J,
      (∑ a : A, μ a * p j a) ^ (2 * k) ≤ ∑ a : A, p j a * (μ a) ^ (2 * k) := by
    intro j
    have hsmul : ∑ a : A, μ a * p j a = ∑ a : A, p j a • μ a := by
      refine Finset.sum_congr rfl ?_
      intro a _
      rw [smul_eq_mul, mul_comm]
    rw [hsmul]
    simpa [smul_eq_mul] using
      hconv.map_sum_le (fun a _ => hp_nonneg j a) (hp_row j) (fun a _ => Set.mem_univ (μ a))
  calc
    ∑ j : J, (∑ a : A, μ a * p j a) ^ (2 * k)
        ≤ ∑ j : J, ∑ a : A, p j a * (μ a) ^ (2 * k) :=
          Finset.sum_le_sum (fun j _ => hjensen j)
    _ = ∑ a : A, ∑ j : J, p j a * (μ a) ^ (2 * k) := Finset.sum_comm
    _ = ∑ a : A, (∑ j : J, p j a) * (μ a) ^ (2 * k) := by
          refine Finset.sum_congr rfl ?_
          intro a _
          rw [Finset.sum_mul]
    _ ≤ ∑ a : A, 1 * (μ a) ^ (2 * k) := by
          refine Finset.sum_le_sum ?_
          intro a _
          have hpow : 0 ≤ (μ a) ^ (2 * k) := (even_two_mul k).pow_nonneg (μ a)
          exact mul_le_mul_of_nonneg_right (hp_col a) hpow
    _ = ∑ a : A, (μ a) ^ (2 * k) := by simp

/-- Non-negative arithmetic defect lower bound from `jensen_bessel_even_power_trace`
and multiplicities `m(a) ≥ 1`. -/
theorem jensen_bessel_defect_nonneg {J A : Type*} [Fintype J] [Fintype A]
    (p : J → A → ℝ) (hp_nonneg : ∀ j a, 0 ≤ p j a)
    (hp_row : ∀ j, ∑ a : A, p j a = 1) (hp_col : ∀ a, ∑ j : J, p j a ≤ 1)
    (μ : A → ℝ) (m : A → ℕ) (hm : ∀ a, 1 ≤ m a) (k : ℕ) :
    ∑ a : A, ((m a - 1 : ℕ) : ℝ) * (μ a) ^ (2 * k) ≤
      ∑ a : A, (m a : ℝ) * (μ a) ^ (2 * k) - ∑ j : J, (∑ a : A, μ a * p j a) ^ (2 * k) := by
  have htrace := jensen_bessel_even_power_trace p hp_nonneg hp_row hp_col μ k
  have hsplit : ∑ a : A, ((m a - 1 : ℕ) : ℝ) * (μ a) ^ (2 * k) =
      ∑ a : A, (m a : ℝ) * (μ a) ^ (2 * k) - ∑ a : A, (μ a) ^ (2 * k) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro a _
    rw [Nat.cast_sub (hm a), Nat.cast_one]
    ring
  linarith

/-- Window excess-multiplicity lower bound `E_W / W^(2k) ≤ ∑_{i ∈ s} (m_i - 1) / (γ_i - z₀)^(2k)`. -/
theorem excess_defect_lower_bound {ι : Type*} (s : Finset ι) (m : ι → ℕ) (γ : ι → ℝ)
    (z₀ W : ℝ) (k : ℕ)
    (hs : ∀ i ∈ s, |γ i - z₀| ≤ W) (hne : ∀ i ∈ s, γ i ≠ z₀) :
    ((∑ i ∈ s, (m i - 1) : ℕ) : ℝ) / W ^ (2 * k) ≤
      ∑ i ∈ s, ((m i - 1 : ℕ) : ℝ) / (γ i - z₀) ^ (2 * k) := by
  rw [Nat.cast_sum]
  simp_rw [div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_le_sum ?_
  intro i hi
  have hm_nonneg : 0 ≤ ((m i - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hγ_pos : 0 < (γ i - z₀) ^ (2 * k) := by
    have hsub : γ i - z₀ ≠ 0 := sub_ne_zero.mpr (hne i hi)
    rw [pow_mul]
    exact pow_pos (sq_pos_of_ne_zero hsub) k
  have hpow_le : (γ i - z₀) ^ (2 * k) ≤ W ^ (2 * k) := by
    have habs_eq : (γ i - z₀) ^ (2 * k) = |γ i - z₀| ^ (2 * k) := by
      rw [← (even_two_mul k).pow_abs]
    rw [habs_eq]
    exact pow_le_pow_left₀ (abs_nonneg _) (hs i hi) (2 * k)
  simpa [div_eq_mul_inv] using div_le_div_of_nonneg_left hm_nonneg hγ_pos hpow_le

/-- Core arithmetic certificate implication: if `c_χ ∣ E_W`, `E_W / W^(2k) ≤ D`, and
`W < (c_χ / D)^(1 / (2k))`, then `E_W = 0`. -/
theorem excess_eq_zero_of_cert (W D : ℝ) (k c_χ E_W : ℕ)
    (hW : 0 < W) (hk : 1 ≤ k) (hc : c_χ ∈ ({1, 2} : Set ℕ))
    (hdvd : c_χ ∣ E_W) (hD : 0 < D)
    (hbound : (E_W : ℝ) / W ^ (2 * k) ≤ D)
    (hcert : W < ((c_χ : ℝ) / D) ^ (1 / (2 * k : ℝ))) :
    E_W = 0 := by
  have hc_pos : 0 < c_χ := by
    rcases hc with rfl | rfl <;> omega
  have hc_real_pos : (0 : ℝ) < (c_χ : ℝ) := Nat.cast_pos.mpr hc_pos
  have hk_real_pos : (0 : ℝ) < (2 * k : ℝ) := by
    have : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hk)
    linarith
  have hk_real_ne : (2 * k : ℝ) ≠ 0 := ne_of_gt hk_real_pos
  have hrpow_lt : W ^ (2 * k : ℝ) < (((c_χ : ℝ) / D) ^ (1 / (2 * k : ℝ))) ^ (2 * k : ℝ) :=
    Real.rpow_lt_rpow (le_of_lt hW) hcert hk_real_pos
  have hLHS : W ^ (2 * k : ℝ) = W ^ (2 * k) := by
    rw [← Real.rpow_natCast W (2 * k)]
    push_cast
    rfl
  have hRHS : (((c_χ : ℝ) / D) ^ (1 / (2 * k : ℝ))) ^ (2 * k : ℝ) = (c_χ : ℝ) / D := by
    rw [← Real.rpow_mul (div_nonneg (le_of_lt hc_real_pos) (le_of_lt hD)),
      one_div_mul_cancel hk_real_ne, Real.rpow_one]
  rw [hLHS, hRHS] at hrpow_lt
  have hW_pow_pos : 0 < W ^ (2 * k) := pow_pos hW (2 * k)
  have hE_le : (E_W : ℝ) ≤ D * W ^ (2 * k) := (div_le_iff₀ hW_pow_pos).mp hbound
  have hDW_lt : D * W ^ (2 * k) < (c_χ : ℝ) := (lt_div_iff₀' hD).mp hrpow_lt
  have hE_lt_real : (E_W : ℝ) < (c_χ : ℝ) := lt_of_le_of_lt hE_le hDW_lt
  have hE_lt : E_W < c_χ := Nat.cast_lt.mp hE_lt_real
  exact Nat.eq_zero_of_dvd_of_lt hdvd hE_lt

/-- Suzuki Finite Simplicity Window Certificate (Theorem 10.5(3)):
given a finite window `{i | |γ_i - z₀| ≤ W}` with excess multiplicity `E_W` satisfying
`c_χ ∣ E_W`, `E_W / W^(2k) ≤ D`, and `W < (c_χ / D)^(1 / (2k))`, we conclude
`E_W = 0` and every zero in `[z₀ - W, z₀ + W]` is simple (`m_i = 1`). -/
theorem suzuki_simplicity_window_certificate {ι : Type*} (s : Finset ι)
    (m : ι → ℕ) (γ : ι → ℝ) (z₀ W D : ℝ) (k c_χ E_W : ℕ)
    (hs : ∀ i, i ∈ s ↔ |γ i - z₀| ≤ W)
    (hm : ∀ i ∈ s, 1 ≤ m i)
    (hW : 0 < W) (hk : 1 ≤ k) (hc : c_χ ∈ ({1, 2} : Set ℕ))
    (hE : E_W = ∑ i ∈ s, (m i - 1))
    (hdvd : c_χ ∣ E_W) (hD : 0 < D)
    (hbound : (E_W : ℝ) / W ^ (2 * k) ≤ D)
    (hcert : W < ((c_χ : ℝ) / D) ^ (1 / (2 * k : ℝ))) :
    E_W = 0 ∧ ∀ i, |γ i - z₀| ≤ W → m i = 1 := by
  have hE0 : E_W = 0 := excess_eq_zero_of_cert W D k c_χ E_W hW hk hc hdvd hD hbound hcert
  refine ⟨hE0, ?_⟩
  intro i hi
  have his : i ∈ s := (hs i).mpr hi
  have hsum0 : ∑ j ∈ s, (m j - 1) = 0 := hE ▸ hE0
  have hsub0 : m i - 1 = 0 := (Finset.sum_eq_zero_iff.mp hsum0) i his
  have hge1 : 1 ≤ m i := hm i his
  omega

/-- Defect-sum form of Suzuki's Finite Simplicity Window Certificate, combining
`excess_defect_lower_bound` with `suzuki_simplicity_window_certificate`. -/
theorem suzuki_simplicity_window_certificate_of_defect {ι : Type*} (s : Finset ι)
    (m : ι → ℕ) (γ : ι → ℝ) (z₀ W D : ℝ) (k c_χ E_W : ℕ)
    (hs : ∀ i, i ∈ s ↔ |γ i - z₀| ≤ W)
    (hne : ∀ i ∈ s, γ i ≠ z₀) (hm : ∀ i ∈ s, 1 ≤ m i)
    (hW : 0 < W) (hk : 1 ≤ k) (hc : c_χ ∈ ({1, 2} : Set ℕ))
    (hE : E_W = ∑ i ∈ s, (m i - 1))
    (hdvd : c_χ ∣ E_W) (hD : 0 < D)
    (hdefect : ∑ i ∈ s, ((m i - 1 : ℕ) : ℝ) / (γ i - z₀) ^ (2 * k) ≤ D)
    (hcert : W < ((c_χ : ℝ) / D) ^ (1 / (2 * k : ℝ))) :
    E_W = 0 ∧ ∀ i, |γ i - z₀| ≤ W → m i = 1 := by
  have hbound : (E_W : ℝ) / W ^ (2 * k) ≤ D := by
    rw [hE]
    exact (excess_defect_lower_bound s m γ z₀ W k (fun i hi => (hs i).mp hi) hne).trans hdefect
  exact suzuki_simplicity_window_certificate s m γ z₀ W D k c_χ E_W hs hm hW hk hc hE hdvd hD
    hbound hcert

end HilbertPolyaAlpoge

end
