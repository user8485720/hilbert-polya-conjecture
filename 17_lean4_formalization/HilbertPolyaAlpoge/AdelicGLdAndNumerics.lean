module

public import HilbertPolyaAlpoge.CoreDefs
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Data.List.TFAE

@[expose] public section

/-!
# Connes Adelic Splitting, Prime Numerics Bounds, Berry–Keating No-Go, and `GL_d` Equivalence

Formalizes Sections 10, 11, 12, and 13 of the monograph:

1. **Section 12.1(i) — Berry–Keating Mellin–Log Unitary Equivalence & No-Go**:
   `bkMellinMap`, `bkDilation`, dilation-to-translation conjugation (`bkMellinMap_dilation`),
   `L²(ℝ₊) ≃ L²(ℝ)` norm and inner-product isometry (`bkMellinMap_isometry`,
   `bkMellinMap_inner_isometry`), generator intertwining (`bkMellinMap_generator_intertwining`),
   and empty point spectrum (`bk_no_point_spectrum`).
2. **Section 11 — Prime Numerics Krylov–Bogoliubov Certificate & Rayleigh–Ritz Bound**:
   `krylov_bogoliubov_spectral_distance` (Proposition 11.2) and
   `finite_hermitian_rayleigh_ritz_bound` (Theorem 11.3).
3. **Sections 10.4 & 12.2(iii) — Artin–Dedekind Direct-Sum Splitting & Weyl Cancellation**:
   finite abelian character orthogonality (`character_orthogonality`), exact direct-sum
   multiplicity preservation (`artin_dedekind_direct_sum_multiplicity`) vs. scalar cyclic collapse
   (`artin_cyclic_collapse`), and Weyl asymmetric branch cancellation
   (`weyl_asymmetric_branch_cancellation`).
4. **Section 13 — Conditional `GL_d` Automorphic 4-Way Hilbert–Pólya Equivalence (`List.TFAE`)**:
   `AutomorphicSpectralPackage` (covering possibly non-self-dual cuspidal representations `π`)
   and `gl_d_automorphic_hilbert_polya_tfae` (Theorem 13.4).
-/

noncomputable section

open Complex MeasureTheory
open scoped InnerProductSpace ENNReal Topology

namespace HilbertPolyaAlpoge

/-! ## Section 1: Berry–Keating Mellin–Log Unitary Equivalence & No-Go (Theorem 12.1(i)) -/

/-- Unitary Mellin–log transform `(W ψ)(u) = exp(u / 2) • ψ(exp u)` mapping `L²(ℝ₊)` to `L²(ℝ)`. -/
def bkMellinMap (ψ : ℝ → ℂ) (u : ℝ) : ℂ :=
  Real.exp (u / 2) • ψ (Real.exp u)

/-- Unitary multiplicative dilation `(V_t ψ)(x) = exp(-t / 2) • ψ(exp(-t) * x)` on `ℝ₊`. -/
def bkDilation (t : ℝ) (ψ : ℝ → ℂ) (x : ℝ) : ℂ :=
  Real.exp (-t / 2) • ψ (Real.exp (-t) * x)

/-- Berry–Keating dilation generator `H_BK ψ(x) = +i * (x * ψ'(x) + (1 / 2) * ψ(x))`. -/
def bkGen (ψ : ℝ → ℂ) (x : ℝ) : ℂ :=
  Complex.I * ((x : ℂ) * deriv ψ x + (1 / 2 : ℂ) * ψ x)

@[simp]
theorem bkDilation_zero (ψ : ℝ → ℂ) : bkDilation 0 ψ = ψ := by
  ext x
  simp [bkDilation]

theorem bkDilation_add (s t : ℝ) (ψ : ℝ → ℂ) :
    bkDilation s (bkDilation t ψ) = bkDilation (s + t) ψ := by
  ext x
  simp only [bkDilation, smul_smul, ← Real.exp_add, ← mul_assoc]
  rw [show -s / 2 + -t / 2 = -(s + t) / 2 by ring,
    show -t + -s = -(s + t) by ring]

/-- Unitary intertwining of multiplicative dilation `bkDilation` with translation `translate`. -/
theorem bkMellinMap_dilation (t : ℝ) (ψ : ℝ → ℂ) (u : ℝ) :
    bkMellinMap (bkDilation t ψ) u = translate t (bkMellinMap ψ) u := by
  unfold bkMellinMap bkDilation translate
  rw [smul_smul, ← Real.exp_add, ← Real.exp_add]
  rw [show u / 2 + -t / 2 = (u - t) / 2 by ring,
    show -t + u = u - t by ring]

theorem bkMellinMap_dilation_eq (t : ℝ) (ψ : ℝ → ℂ) :
    bkMellinMap (bkDilation t ψ) = translate t (bkMellinMap ψ) := by
  ext u
  exact bkMellinMap_dilation t ψ u

/-- `bkMellinMap` preserves the `L²` norm between `L²(ℝ₊, dx)` and `L²(ℝ, du)`. -/
theorem bkMellinMap_isometry (ψ : ℝ → ℂ) :
    ∫ u : ℝ, ‖bkMellinMap ψ u‖ ^ 2 = ∫ x in Set.Ioi (0 : ℝ), ‖ψ x‖ ^ 2 := by
  have hpt : ∀ u : ℝ, ‖bkMellinMap ψ u‖ ^ 2 = Real.exp u • (‖ψ (Real.exp u)‖ ^ 2) := by
    intro u
    unfold bkMellinMap
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_pow, smul_eq_mul]
    congr 1
    rw [sq, ← Real.exp_add, add_halves]
  simp_rw [hpt]
  exact MeasureTheory.integral_comp_exp (fun x : ℝ => ‖ψ x‖ ^ 2)

/-- `bkMellinMap` preserves the full `L²` inner product between `L²(ℝ₊, dx)` and `L²(ℝ, du)`. -/
theorem bkMellinMap_inner_isometry (φ ψ : ℝ → ℂ) :
    ∫ u : ℝ, starRingEnd ℂ (bkMellinMap φ u) * bkMellinMap ψ u =
      ∫ x in Set.Ioi (0 : ℝ), starRingEnd ℂ (φ x) * ψ x := by
  have hpt : ∀ u : ℝ,
      starRingEnd ℂ (bkMellinMap φ u) * bkMellinMap ψ u =
        Real.exp u • (starRingEnd ℂ (φ (Real.exp u)) * ψ (Real.exp u)) := by
    intro u
    unfold bkMellinMap
    rw [Complex.real_smul, Complex.real_smul, map_mul, Complex.conj_ofReal]
    have hexp : (Real.exp (u / 2) : ℂ) * (Real.exp (u / 2) : ℂ) = (Real.exp u : ℂ) := by
      rw [← Complex.ofReal_mul, ← Real.exp_add, add_halves]
    calc
      (Real.exp (u / 2) : ℂ) * starRingEnd ℂ (φ (Real.exp u)) *
          ((Real.exp (u / 2) : ℂ) * ψ (Real.exp u))
        = ((Real.exp (u / 2) : ℂ) * (Real.exp (u / 2) : ℂ)) *
            (starRingEnd ℂ (φ (Real.exp u)) * ψ (Real.exp u)) := by ring
      _ = Real.exp u • (starRingEnd ℂ (φ (Real.exp u)) * ψ (Real.exp u)) := by
          rw [hexp, Complex.real_smul]
  simp_rw [hpt]
  exact MeasureTheory.integral_comp_exp (fun x : ℝ => starRingEnd ℂ (φ x) * ψ x)

/-- Equivalence of `L²` integrability under `bkMellinMap`. -/
theorem bkMellinMap_integrable_sq (ψ : ℝ → ℂ) :
    Integrable (fun u : ℝ => ‖bkMellinMap ψ u‖ ^ 2) ↔
      IntegrableOn (fun x : ℝ => ‖ψ x‖ ^ 2) (Set.Ioi (0 : ℝ)) := by
  have hpt : (fun u : ℝ => ‖bkMellinMap ψ u‖ ^ 2) =
      (fun u : ℝ => Real.exp u • (‖ψ (Real.exp u)‖ ^ 2)) := by
    ext u
    unfold bkMellinMap
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_pow, smul_eq_mul]
    congr 1
    rw [sq, ← Real.exp_add, add_halves]
  rw [hpt]
  exact MeasureTheory.integrable_comp_exp (fun x : ℝ => ‖ψ x‖ ^ 2)

private theorem hasDerivAt_bkMellinMap {ψ : ℝ → ℂ} {u : ℝ}
    (hψ : DifferentiableAt ℝ ψ (Real.exp u)) :
    HasDerivAt (bkMellinMap ψ)
      ((Real.exp (u / 2) : ℂ) *
        ((Real.exp u : ℂ) * deriv ψ (Real.exp u) + (1 / 2 : ℂ) * ψ (Real.exp u))) u := by
  have hhalf : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) u := by
    simpa using (hasDerivAt_id u).div_const (2 : ℝ)
  have hexp_half : HasDerivAt (fun t : ℝ => Real.exp (t / 2)) (Real.exp (u / 2) * (1 / 2)) u := by
    simpa [Function.comp_def] using (Real.hasDerivAt_exp (u / 2)).comp u hhalf
  have hexp_halfℂ :
      HasDerivAt (fun t : ℝ => (Real.exp (t / 2) : ℂ))
        ((Real.exp (u / 2) * (1 / 2) : ℝ) : ℂ) u :=
    hexp_half.ofReal_comp
  have hcomp :
      HasDerivAt (fun t : ℝ => ψ (Real.exp t)) (Real.exp u • deriv ψ (Real.exp u)) u :=
    hψ.hasDerivAt.scomp u (Real.hasDerivAt_exp u)
  have hfun : ((fun t : ℝ => (Real.exp (t / 2) : ℂ)) * (fun t : ℝ => ψ (Real.exp t))) =
      bkMellinMap ψ := by
    ext t
    simp [bkMellinMap, Complex.real_smul]
  have hmul : HasDerivAt (bkMellinMap ψ)
      (((Real.exp (u / 2) * (1 / 2) : ℝ) : ℂ) * ψ (Real.exp u) +
        (Real.exp (u / 2) : ℂ) * (Real.exp u • deriv ψ (Real.exp u))) u :=
    hfun ▸ (hexp_halfℂ.mul hcomp)
  convert hmul using 1
  simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat,
    Complex.real_smul]
  ring

/-- Generator intertwining: `bkMellinMap (bkGen ψ) u = dilationGen (bkMellinMap ψ) u`. -/
theorem bkMellinMap_bkGen {ψ : ℝ → ℂ} (u : ℝ) (hψ : DifferentiableAt ℝ ψ (Real.exp u)) :
    bkMellinMap (bkGen ψ) u = dilationGen (bkMellinMap ψ) u := by
  rw [dilationGen, (hasDerivAt_bkMellinMap hψ).deriv]
  unfold bkMellinMap bkGen
  rw [Complex.real_smul]
  ring

/-- Generator intertwining in `x > 0` coordinates (`u = log x`). -/
theorem bkMellinMap_generator_intertwining {ψ : ℝ → ℂ} {x : ℝ}
    (hx : 0 < x) (hψ : DifferentiableAt ℝ ψ x) :
    Complex.I * ((x : ℂ) * deriv ψ x + (1 / 2 : ℂ) * ψ x) =
      (Real.exp (-Real.log x / 2) : ℂ) * dilationGen (bkMellinMap ψ) (Real.log x) := by
  have hlog : Real.exp (Real.log x) = x := Real.exp_log hx
  have hψ' : DifferentiableAt ℝ ψ (Real.exp (Real.log x)) := by simpa [hlog] using hψ
  have hgen := bkMellinMap_bkGen (Real.log x) hψ'
  have hgen' : (Real.exp (Real.log x / 2) : ℂ) *
      (Complex.I * ((x : ℂ) * deriv ψ x + (1 / 2 : ℂ) * ψ x)) =
      dilationGen (bkMellinMap ψ) (Real.log x) := by
    simpa [bkMellinMap, bkGen, hlog, Complex.real_smul] using hgen
  have hexp :
      (Real.exp (-Real.log x / 2) : ℂ) * (Real.exp (Real.log x / 2) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.exp_add]
    simp [show -Real.log x / 2 + Real.log x / 2 = 0 by ring]
  calc
    Complex.I * ((x : ℂ) * deriv ψ x + (1 / 2 : ℂ) * ψ x)
      = ((Real.exp (-Real.log x / 2) : ℂ) * (Real.exp (Real.log x / 2) : ℂ)) *
          (Complex.I * ((x : ℂ) * deriv ψ x + (1 / 2 : ℂ) * ψ x)) := by rw [hexp, one_mul]
    _ = (Real.exp (-Real.log x / 2) : ℂ) *
          ((Real.exp (Real.log x / 2) : ℂ) *
            (Complex.I * ((x : ℂ) * deriv ψ x + (1 / 2 : ℂ) * ψ x))) := by ring
    _ = (Real.exp (-Real.log x / 2) : ℂ) * dilationGen (bkMellinMap ψ) (Real.log x) := by
        rw [hgen']

/-- Berry–Keating No-Go (`Spec_pp(H_BK) = ∅`): no nonzero `L²(ℝ₊)` differentiable eigenfunction
of `bkGen` exists for any real eigenvalue `γ`. -/
theorem bk_no_point_spectrum {ψ : ℝ → ℂ} {γ : ℝ}
    (hdiff : ∀ x : ℝ, 0 < x → DifferentiableAt ℝ ψ x)
    (heig : ∀ x : ℝ, 0 < x → bkGen ψ x = (γ : ℂ) * ψ x)
    (hl2 : IntegrableOn (fun x : ℝ => ‖ψ x‖ ^ 2) (Set.Ioi (0 : ℝ))) :
    ∀ x : ℝ, 0 < x → ψ x = 0 := by
  let h : ℝ → ℂ := bkMellinMap ψ
  have hdiff_h : Differentiable ℝ h := fun u =>
    (hasDerivAt_bkMellinMap (hdiff (Real.exp u) (Real.exp_pos u))).differentiableAt
  have heig_h : ∀ u : ℝ, dilationGen h u = (γ : ℂ) * h u := by
    intro u
    change dilationGen (bkMellinMap ψ) u = (γ : ℂ) * bkMellinMap ψ u
    rw [← bkMellinMap_bkGen u (hdiff (Real.exp u) (Real.exp_pos u))]
    simp only [bkMellinMap, Complex.real_smul, heig (Real.exp u) (Real.exp_pos u)]
    ring
  let g : ℝ → ℂ := fun u => h u * Complex.exp (Complex.I * (γ : ℂ) * (u : ℂ))
  have hexp_has : ∀ u : ℝ,
      HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * (γ : ℂ) * (t : ℂ)))
        (Complex.exp (Complex.I * (γ : ℂ) * (u : ℂ)) * (Complex.I * (γ : ℂ))) u := by
    intro u
    have hlin : HasDerivAt (fun t : ℝ => Complex.I * (γ : ℂ) * (t : ℂ))
        (Complex.I * (γ : ℂ)) u := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).const_mul (Complex.I * (γ : ℂ))
    simpa [Function.comp_def, smul_eq_mul, mul_comm] using
      (Complex.hasDerivAt_exp (Complex.I * (γ : ℂ) * (u : ℂ))).scomp u hlin
  have hg_has : ∀ u : ℝ,
      HasDerivAt g
        (deriv h u * Complex.exp (Complex.I * (γ : ℂ) * (u : ℂ)) +
          h u * (Complex.exp (Complex.I * (γ : ℂ) * (u : ℂ)) * (Complex.I * (γ : ℂ)))) u := by
    intro u
    have hfun : (h * fun t : ℝ => Complex.exp (Complex.I * (γ : ℂ) * (t : ℂ))) = g := rfl
    exact hfun ▸ ((hdiff_h u).hasDerivAt.mul (hexp_has u))
  have hg_diff : Differentiable ℝ g := fun u => (hg_has u).differentiableAt
  have hg_deriv : ∀ u : ℝ, deriv g u = 0 := by
    intro u
    rw [(hg_has u).deriv]
    have hdh : deriv h u = -Complex.I * (γ : ℂ) * h u := by
      have h1 : Complex.I * deriv h u = (γ : ℂ) * h u := heig_h u
      calc
        deriv h u = (-Complex.I) * (Complex.I * deriv h u) := by
          rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
        _ = (-Complex.I) * ((γ : ℂ) * h u) := by rw [h1]
        _ = -Complex.I * (γ : ℂ) * h u := by ring
    rw [hdh]
    ring
  have hg_const : ∀ u : ℝ, g u = g 0 := fun u => is_const_of_deriv_eq_zero hg_diff hg_deriv u 0
  have hnorm_const : ∀ u : ℝ, ‖h u‖ ^ 2 = ‖h 0‖ ^ 2 := by
    intro u
    have hgu := hg_const u
    have heq : h u = h 0 * Complex.exp (-(Complex.I * (γ : ℂ) * (u : ℂ))) := by
      have h0 : g 0 = h 0 := by simp [g]
      rw [h0] at hgu
      calc
        h u = (h u * Complex.exp (Complex.I * (γ : ℂ) * (u : ℂ))) *
            Complex.exp (-(Complex.I * (γ : ℂ) * (u : ℂ))) := by
          rw [mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
        _ = h 0 * Complex.exp (-(Complex.I * (γ : ℂ) * (u : ℂ))) := by rw [← hgu]
    rw [heq, norm_mul, Complex.norm_exp]
    have hre : (-(Complex.I * (γ : ℂ) * (u : ℂ))).re = 0 := by simp
    rw [hre, Real.exp_zero, mul_one]
  have hint_h : Integrable (fun u : ℝ => ‖h u‖ ^ 2) :=
    (bkMellinMap_integrable_sq ψ).2 hl2
  have hint_const : Integrable (fun _ : ℝ => ‖h 0‖ ^ 2) := by
    simpa [hnorm_const] using hint_h
  have hzero : ‖h 0‖ ^ 2 = 0 := by
    rcases integrable_const_iff.mp hint_const with h0 | hfin
    · exact h0
    · exfalso
      have hlt : (volume : Measure ℝ) Set.univ < ⊤ := hfin.measure_univ_lt_top
      rw [Real.volume_univ] at hlt
      exact (lt_irrefl ⊤) hlt
  have hh0 : ∀ u : ℝ, h u = 0 := by
    intro u
    have hu : ‖h u‖ ^ 2 = 0 := by rw [hnorm_const u, hzero]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hu)
  intro x hx
  have hlog := hh0 (Real.log x)
  simp only [h, bkMellinMap, Real.exp_log hx, Complex.real_smul, mul_eq_zero,
    Complex.ofReal_eq_zero] at hlog
  rcases hlog with hexp0 | hψ0
  · exact absurd hexp0 (Real.exp_pos _).ne'
  · exact hψ0

/-! ## Section 2: Krylov–Bogoliubov Spectral Certificate & Rayleigh–Ritz Bound (Prop 11.2 & Thm 11.3) -/

/-- Proposition 11.2 (Non-Circular Krylov–Bogoliubov Spectral Certificate):
if `d ≤ |γ i - lam|` everywhere on the support of a normalized weighted `ℓ²` state `c`,
then `d² ≤ ∑' i, w i * (γ i - lam)² * ‖c i‖²`. -/
theorem krylov_bogoliubov_spectral_distance {ι : Type*}
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (c : ι → ℂ) (γ : ι → ℝ) (lam d : ℝ)
    (hnorm : ∑' i, w i * ‖c i‖ ^ 2 = 1)
    (hsumm : Summable fun i => w i * (γ i - lam) ^ 2 * ‖c i‖ ^ 2)
    (hd0 : 0 ≤ d) (hd : ∀ i, d ≤ |γ i - lam|) :
    d ^ 2 ≤ ∑' i, w i * (γ i - lam) ^ 2 * ‖c i‖ ^ 2 := by
  have hsumm_norm : Summable fun i => w i * ‖c i‖ ^ 2 := by
    by_contra hns
    rw [tsum_eq_zero_of_not_summable hns] at hnorm
    norm_num at hnorm
  have hsumm_d : Summable fun i => d ^ 2 * (w i * ‖c i‖ ^ 2) :=
    hsumm_norm.mul_left (d ^ 2)
  have hle : ∀ i, d ^ 2 * (w i * ‖c i‖ ^ 2) ≤ w i * (γ i - lam) ^ 2 * ‖c i‖ ^ 2 := by
    intro i
    have hsq : d ^ 2 ≤ (γ i - lam) ^ 2 := by
      calc
        d ^ 2 ≤ |γ i - lam| ^ 2 := pow_le_pow_left₀ hd0 (hd i) 2
        _ = (γ i - lam) ^ 2 := sq_abs (γ i - lam)
    have hwc : 0 ≤ w i * ‖c i‖ ^ 2 := mul_nonneg (hw i) (sq_nonneg _)
    calc
      d ^ 2 * (w i * ‖c i‖ ^ 2) ≤ (γ i - lam) ^ 2 * (w i * ‖c i‖ ^ 2) :=
        mul_le_mul_of_nonneg_right hsq hwc
      _ = w i * (γ i - lam) ^ 2 * ‖c i‖ ^ 2 := by ring
  calc
    d ^ 2 = d ^ 2 * ∑' i, w i * ‖c i‖ ^ 2 := by rw [hnorm, mul_one]
    _ = ∑' i, d ^ 2 * (w i * ‖c i‖ ^ 2) := tsum_mul_left.symm
    _ ≤ ∑' i, w i * (γ i - lam) ^ 2 * ‖c i‖ ^ 2 := hsumm_d.tsum_le_tsum hle hsumm

/-- Square-root form of the Krylov–Bogoliubov distance certificate. -/
theorem krylov_bogoliubov_spectral_distance_sqrt {ι : Type*}
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (c : ι → ℂ) (γ : ι → ℝ) (lam d : ℝ)
    (hnorm : ∑' i, w i * ‖c i‖ ^ 2 = 1)
    (hsumm : Summable fun i => w i * (γ i - lam) ^ 2 * ‖c i‖ ^ 2)
    (hd0 : 0 ≤ d) (hd : ∀ i, d ≤ |γ i - lam|) :
    d ≤ Real.sqrt (∑' i, w i * (γ i - lam) ^ 2 * ‖c i‖ ^ 2) :=
  Real.le_sqrt_of_sq_le
    (krylov_bogoliubov_spectral_distance w hw c γ lam d hnorm hsumm hd0 hd)

/-- Theorem 11.3(a) (Finite-Dimensional Hermitian Rayleigh–Ritz Bound):
for any self-adjoint linear operator `H` on a finite-dimensional complex inner product space `W`,
any nonzero `ψ : W`, and any target `γ_star : ℝ`, there exists an eigenpair `(μ, v)` of `H`
with `|μ - γ_star| * ‖ψ‖ ≤ ‖H ψ - (γ_star : ℂ) • ψ‖`. -/
theorem finite_hermitian_rayleigh_ritz_bound
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
    {H : W →ₗ[ℂ] W} (hH : H.IsSymmetric)
    (ψ : W) (hψ : ψ ≠ 0) (γ_star : ℝ) :
    ∃ μ : ℝ, (∃ v : W, v ≠ 0 ∧ H v = (μ : ℂ) • v) ∧
      |μ - γ_star| * ‖ψ‖ ≤ ‖H ψ - (γ_star : ℂ) • ψ‖ := by
  have : Nontrivial W := ⟨⟨ψ, 0, hψ⟩⟩
  have hn_pos : 0 < Module.finrank ℂ W := Module.finrank_pos
  have : Nonempty (Fin (Module.finrank ℂ W)) := Fin.pos_iff_nonempty.mp hn_pos
  let b := hH.eigenvectorBasis (rfl : Module.finrank ℂ W = Module.finrank ℂ W)
  let μs := hH.eigenvalues (rfl : Module.finrank ℂ W = Module.finrank ℂ W)
  obtain ⟨i₀, _, hi₀⟩ :=
    Finset.exists_min_image Finset.univ
      (fun i : Fin (Module.finrank ℂ W) => |μs i - γ_star|) Finset.univ_nonempty
  refine ⟨μs i₀, ⟨b i₀, ?_, hH.apply_eigenvectorBasis rfl i₀⟩, ?_⟩
  · intro hb0
    have h1 : ‖b i₀‖ = 1 := b.orthonormal.norm_eq_one i₀
    rw [hb0, norm_zero] at h1
    norm_num at h1
  · have hψ_norm : ∑ i : Fin (Module.finrank ℂ W), ‖b.repr ψ i‖ ^ 2 = ‖ψ‖ ^ 2 := by
      simp_rw [b.repr_apply_apply]
      exact b.sum_sq_norm_inner_right ψ
    have hres_norm :
        ‖H ψ - (γ_star : ℂ) • ψ‖ ^ 2 =
          ∑ i : Fin (Module.finrank ℂ W), |μs i - γ_star| ^ 2 * ‖b.repr ψ i‖ ^ 2 := by
      have h1 : ∑ i : Fin (Module.finrank ℂ W), ‖b.repr (H ψ - (γ_star : ℂ) • ψ) i‖ ^ 2 =
          ‖H ψ - (γ_star : ℂ) • ψ‖ ^ 2 := by
        simp_rw [b.repr_apply_apply]
        exact b.sum_sq_norm_inner_right (H ψ - (γ_star : ℂ) • ψ)
      rw [← h1]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hcoeff : b.repr (H ψ - (γ_star : ℂ) • ψ) i =
          ((μs i - γ_star : ℝ) : ℂ) * b.repr ψ i := by
        have heig : b.repr (H ψ) i = (μs i : ℂ) * b.repr ψ i := by
          simpa [b, μs] using hH.eigenvectorBasis_apply_self_apply rfl ψ i
        rw [map_sub, map_smul, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, heig]
        push_cast
        ring
      rw [hcoeff, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
    have hsq_le : (|μs i₀ - γ_star| * ‖ψ‖) ^ 2 ≤ ‖H ψ - (γ_star : ℂ) • ψ‖ ^ 2 := by
      calc
        (|μs i₀ - γ_star| * ‖ψ‖) ^ 2
          = |μs i₀ - γ_star| ^ 2 * ‖ψ‖ ^ 2 := by ring
        _ = |μs i₀ - γ_star| ^ 2 * ∑ i : Fin (Module.finrank ℂ W), ‖b.repr ψ i‖ ^ 2 := by
            rw [hψ_norm]
        _ = ∑ i : Fin (Module.finrank ℂ W), |μs i₀ - γ_star| ^ 2 * ‖b.repr ψ i‖ ^ 2 :=
            Finset.mul_sum _ _ _
        _ ≤ ∑ i : Fin (Module.finrank ℂ W), |μs i - γ_star| ^ 2 * ‖b.repr ψ i‖ ^ 2 := by
            refine Finset.sum_le_sum fun i _ => ?_
            exact mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (abs_nonneg _) (hi₀ i (Finset.mem_univ i)) 2)
              (sq_nonneg _)
        _ = ‖H ψ - (γ_star : ℂ) • ψ‖ ^ 2 := hres_norm.symm
    exact le_of_sq_le_sq hsq_le (norm_nonneg _)

/-! ## Section 3: Artin–Dedekind Direct-Sum Splitting & Weyl Cancellation (Thms 10.6 & 12.2(iii)) -/

section CharacterOrthogonality
open Classical

/-- Character orthogonality on a finite abelian group `G`:
`∑ g : G, (ψ₁ g : ℂ) * conj (ψ₂ g : ℂ) = if ψ₁ = ψ₂ then |G| else 0`. -/
theorem character_orthogonality {G : Type*} [CommGroup G] [Fintype G]
    (ψ₁ ψ₂ : G →* ℂˣ) :
    ∑ g : G, (ψ₁ g : ℂ) * starRingEnd ℂ (ψ₂ g : ℂ) =
      if ψ₁ = ψ₂ then (Fintype.card G : ℂ) else 0 := by
  have hunit : ∀ (ψ : G →* ℂˣ) (g : G), (ψ g : ℂ) * starRingEnd ℂ (ψ g : ℂ) = 1 := by
    intro ψ g
    have hpow : (ψ g : ℂ) ^ Fintype.card G = 1 := by
      have hg : g ^ Fintype.card G = 1 := pow_card_eq_one
      calc
        (ψ g : ℂ) ^ Fintype.card G = ((ψ g ^ Fintype.card G : ℂˣ) : ℂ) := by norm_cast
        _ = ((ψ (g ^ Fintype.card G) : ℂˣ) : ℂ) := by rw [map_pow]
        _ = 1 := by simp [hg]
    have hnorm : ‖(ψ g : ℂ)‖ = 1 := by
      have hnpos : ‖(ψ g : ℂ)‖ ^ Fintype.card G = 1 ^ Fintype.card G := by
        rw [← norm_pow, hpow, norm_one, one_pow]
      exact (pow_left_inj₀ (norm_nonneg _) zero_le_one Fintype.card_pos.ne').mp hnpos
    have hmul : (ψ g : ℂ) * starRingEnd ℂ (ψ g : ℂ) = (Complex.normSq (ψ g : ℂ) : ℂ) :=
      Complex.mul_conj (ψ g : ℂ)
    rw [hmul, Complex.normSq_eq_norm_sq, hnorm, one_pow, Complex.ofReal_one]
  split_ifs with h
  · subst h
    simp only [hunit, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  · have hne : ∃ g₀ : G, ψ₁ g₀ ≠ ψ₂ g₀ := by
      by_contra hall
      push Not at hall
      exact h (MonoidHom.ext hall)
    obtain ⟨g₀, hg₀⟩ := hne
    let c : ℂ := (ψ₁ g₀ : ℂ) * starRingEnd ℂ (ψ₂ g₀ : ℂ)
    have hc_ne : c ≠ 1 := by
      intro hc1
      have hmul2 : (ψ₁ g₀ : ℂ) * (starRingEnd ℂ (ψ₂ g₀ : ℂ) * (ψ₂ g₀ : ℂ)) = (ψ₂ g₀ : ℂ) := by
        calc
          (ψ₁ g₀ : ℂ) * (starRingEnd ℂ (ψ₂ g₀ : ℂ) * (ψ₂ g₀ : ℂ))
            = c * (ψ₂ g₀ : ℂ) := by simp [c, mul_assoc]
          _ = (ψ₂ g₀ : ℂ) := by rw [hc1, one_mul]
      have hcomm : starRingEnd ℂ (ψ₂ g₀ : ℂ) * (ψ₂ g₀ : ℂ) = 1 := by
        rw [mul_comm, hunit ψ₂ g₀]
      rw [hcomm, mul_one] at hmul2
      exact hg₀ (Units.ext hmul2)
    let S : ℂ := ∑ g : G, (ψ₁ g : ℂ) * starRingEnd ℂ (ψ₂ g : ℂ)
    have hshift : c * S = S := by
      calc
        c * S = ∑ g : G, c * ((ψ₁ g : ℂ) * starRingEnd ℂ (ψ₂ g : ℂ)) := Finset.mul_sum _ _ _
        _ = ∑ g : G, (ψ₁ (g₀ * g) : ℂ) * starRingEnd ℂ (ψ₂ (g₀ * g) : ℂ) := by
            refine Finset.sum_congr rfl fun g _ => ?_
            simp only [c, map_mul, Units.val_mul]
            ring
        _ = S := Fintype.sum_equiv (Equiv.mulLeft g₀)
            (fun g : G => (ψ₁ (g₀ * g) : ℂ) * starRingEnd ℂ (ψ₂ (g₀ * g) : ℂ))
            (fun g : G => (ψ₁ g : ℂ) * starRingEnd ℂ (ψ₂ g : ℂ))
            (fun _ => rfl)
    have hzero : (c - 1) * S = 0 := by
      calc
        (c - 1) * S = c * S - S := by ring
        _ = 0 := sub_eq_zero.mpr hshift
    exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hc_ne)

end CharacterOrthogonality

/-- Theorem 10.6(3) (Artin–Dedekind Direct-Sum Multiplicity Preservation):
the Galois direct-sum eigenspace `Π χ : X, (Fin (m χ γ) → ℂ)` has complex dimension
equal to the exact Artin multiplicity `m_K γ = ∑ χ : X, m χ γ`. -/
theorem artin_dedekind_direct_sum_multiplicity {X : Type*} [Fintype X]
    (m : X → ℝ → ℕ) (γ : ℝ) :
    Module.finrank ℂ (∀ χ : X, Fin (m χ γ) → ℂ) = ∑ χ : X, m χ γ := by
  rw [Module.finrank_pi_fintype (R := ℂ)]
  refine Finset.sum_congr rfl fun χ _ => ?_
  rw [Module.finrank_pi (R := ℂ), Fintype.card_fin]

/-- Block-diagonal scaling operator on the Artin–Dedekind direct-sum eigenspace at `γ`. -/
def artinDirectSumOperator {X : Type*} (m : X → ℝ → ℕ) (γ : ℝ) :
    (∀ χ : X, Fin (m χ γ) → ℂ) →ₗ[ℂ] (∀ χ : X, Fin (m χ γ) → ℂ) :=
  (γ : ℂ) • LinearMap.id

@[simp]
theorem artinDirectSumOperator_apply {X : Type*} (m : X → ℝ → ℕ) (γ : ℝ)
    (v : ∀ χ : X, Fin (m χ γ) → ℂ) :
    artinDirectSumOperator m γ v = (γ : ℂ) • v :=
  rfl

/-- Contrast with scalar cyclic GNS: whenever coincident zeros across characters give
`2 ≤ ∑ χ, m χ γ`, the direct-sum dimension strictly exceeds the cyclic dimension `1`. -/
theorem artin_cyclic_collapse {X : Type*} [Fintype X]
    (m : X → ℝ → ℕ) (γ : ℝ) (hcoinc : 2 ≤ ∑ χ : X, m χ γ) :
    Module.finrank ℂ ℂ < Module.finrank ℂ (∀ χ : X, Fin (m χ γ) → ℂ) := by
  rw [Module.finrank_self, artin_dedekind_direct_sum_multiplicity]
  omega

/-- Theorem 12.2(iii) (Weyl Asymmetric Branch Cancellation):
subtracting the negative branch from the positive branch cancels both the main Weyl term
`W_main` and the archimedean term `c_arch` identically. -/
theorem weyl_asymmetric_branch_cancellation (W_main c_arch c_L S_plus S_minus : ℝ) :
    W_main + c_arch + c_L + S_plus - (W_main + c_arch - c_L + S_minus) =
      2 * c_L + (S_plus - S_minus) := by
  ring

/-- For real/self-dual characters (`c_L = 0` and `S_plus = S_minus`), branch asymmetry vanishes. -/
theorem weyl_asymmetric_branch_cancellation_real {W_main c_arch c_L S_plus S_minus : ℝ}
    (hc : c_L = 0) (hS : S_plus = S_minus) :
    W_main + c_arch + c_L + S_plus - (W_main + c_arch - c_L + S_minus) = 0 := by
  rw [weyl_asymmetric_branch_cancellation, hc, hS]
  ring

/-- Summing branches cancels the real-segment phase constant `± c_L` identically. -/
theorem weyl_branch_sum_cancellation (W_main c_arch c_L S_plus S_minus : ℝ) :
    (W_main + c_arch + c_L + S_plus) + (W_main + c_arch - c_L + S_minus) =
      2 * W_main + 2 * c_arch + (S_plus + S_minus) := by
  ring

/-! ## Section 4: Conditional `GL_d` Automorphic 4-Way Hilbert–Pólya Equivalence (Theorem 13.4) -/

/-- Schwarz reflection commutes with complex differentiation when `schwarzReflect f = f`. -/
theorem deriv_schwarzReflect_eq {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hreal : schwarzReflect f = f) (z : ℂ) :
    schwarzReflect (deriv f) z = deriv f z := by
  have hd_conj : HasDerivAt f (deriv f (starRingEnd ℂ z)) (starRingEnd ℂ z) :=
    (hf (starRingEnd ℂ z)).hasDerivAt
  have hlo := hasDerivAt_iff_isLittleO_nhds_zero.mp hd_conj
  have hconj_tend : Filter.Tendsto (starRingEnd ℂ) (𝓝 (0 : ℂ)) (𝓝 (0 : ℂ)) := by
    have hcont : ContinuousAt (starRingEnd ℂ) (0 : ℂ) := Complex.continuous_conj.continuousAt
    simpa only [map_zero] using hcont.tendsto
  have hlo' := hlo.comp_tendsto hconj_tend
  have hlo_reflect :
      (fun h : ℂ => schwarzReflect f (z + h) - schwarzReflect f z -
          h * starRingEnd ℂ (deriv f (starRingEnd ℂ z))) =o[𝓝 (0 : ℂ)] fun h => h := by
    rw [Asymptotics.isLittleO_iff] at hlo' ⊢
    intro c hc
    filter_upwards [hlo' hc] with h hh
    have heq :
        schwarzReflect f (z + h) - schwarzReflect f z -
            h * starRingEnd ℂ (deriv f (starRingEnd ℂ z)) =
          starRingEnd ℂ
            (f (starRingEnd ℂ z + starRingEnd ℂ h) - f (starRingEnd ℂ z) -
              starRingEnd ℂ h * deriv f (starRingEnd ℂ z)) := by
      simp only [schwarzReflect, map_sub, map_add, map_mul, RingHomCompTriple.comp_apply,
        RingHom.id_apply]
    rw [heq, Complex.norm_conj]
    simpa [Function.comp_apply, smul_eq_mul, Complex.norm_conj] using hh
  have hd_refl : HasDerivAt (schwarzReflect f) (starRingEnd ℂ (deriv f (starRingEnd ℂ z))) z :=
    hasDerivAt_iff_isLittleO_nhds_zero.mpr hlo_reflect
  rw [hreal] at hd_refl
  exact hd_refl.unique (hf z).hasDerivAt

universe u

/-- Conditional automorphic spectral package for a (possibly non-self-dual) unitary cuspidal
representation `π` on `GL_d(𝔸_ℚ)`. -/
structure AutomorphicSpectralPackage (ι : Type u) where
  ξ_π : ℂ → ℂ
  ξ_diff : Differentiable ℂ ξ_π
  ξ_reality : schwarzReflect ξ_π = ξ_π
  z_pos : ι → ℂ
  m_π : ι → ℕ+
  nonempty_zeros : Nonempty ι
  zero_iff : ∀ w : ℂ, ξ_π w = 0 ↔ ∃ i : ι, z_pos i = w
  hadamard_log_deriv_im :
    (∀ i : ι, (z_pos i).im = 0) →
    ∀ z : ℂ, 0 < z.im →
      Summable (fun i : ι => (m_π i : ℝ) * z.im / ‖z - z_pos i‖ ^ 2) ∧
      (deriv ξ_π z / ξ_π z).im =
        - ∑' i : ι, (m_π i : ℝ) * z.im / ‖z - z_pos i‖ ^ 2
  Probes : Set (ℂ → ℂ)
  probes_summable :
    ∀ f ∈ Probes, Summable fun i : ι =>
      ‖(m_π i : ℂ) * (f (z_pos i) * starRingEnd ℂ (f (starRingEnd ℂ (z_pos i))))‖
  probes_separate_offline :
    ∀ i₀ : ι, (z_pos i₀).im ≠ 0 →
      ∃ f ∈ Probes,
        schwarzReflect f = f ∧
        (f (z_pos i₀)).re = 0 ∧
        (f (z_pos i₀)).im ≠ 0 ∧
        (∑' i : ι,
          if z_pos i = z_pos i₀ ∨ z_pos i = starRingEnd ℂ (z_pos i₀) then (0 : ℝ)
          else ‖(m_π i : ℂ) * (f (z_pos i) * starRingEnd ℂ (f (starRingEnd ℂ (z_pos i))))‖) <
          (f (z_pos i₀)).im ^ 2

namespace AutomorphicSpectralPackage

section PackageDefs

variable {ι : Type u} (pkg : AutomorphicSpectralPackage ι)

/-- Single summand of the Weil explicit pairing at zero index `i`. -/
def weilTerm (f g : ℂ → ℂ) (i : ι) : ℂ :=
  (pkg.m_π i : ℂ) * (f (pkg.z_pos i) * starRingEnd ℂ (g (starRingEnd ℂ (pkg.z_pos i))))

/-- Automorphic Weil explicit sesquilinear form `W_π(f, g)`. -/
def weilForm (f g : ℂ → ℂ) : ℂ :=
  ∑' i : ι, pkg.weilTerm f g i

/-- Hermite–Biehler companion function `E_π(z) = ξ_π(z) + i ξ_π'(z)`. -/
def hermiteBiehlerE (z : ℂ) : ℂ :=
  pkg.ξ_π z + Complex.I * deriv pkg.ξ_π z

/-- Condition (a): Generalized Inequality (M) / GRH (`z_pos i ∈ ℝ` for all `i`). -/
def GRHCondition : Prop :=
  ∀ i : ι, (pkg.z_pos i).im = 0

/-- Equivalence between `GRHCondition` and all zeros of `ξ_π` lying on `ℝ`. -/
theorem grhCondition_iff_zeros_real :
    pkg.GRHCondition ↔ ∀ w : ℂ, pkg.ξ_π w = 0 → w.im = 0 := by
  constructor
  · intro hgrh w hw
    obtain ⟨i, rfl⟩ := (pkg.zero_iff w).mp hw
    exact hgrh i
  · intro hw i
    exact hw (pkg.z_pos i) ((pkg.zero_iff (pkg.z_pos i)).mpr ⟨i, rfl⟩)

/-- Condition (b): Selberg–Rudnick–Sarnak–Weil positivity on `Probes`. -/
def WeilPositivity : Prop :=
  ∀ f ∈ pkg.Probes, (pkg.weilForm f f).im = 0 ∧ 0 ≤ (pkg.weilForm f f).re

/-- Condition (c): Strict Hermite–Biehler property `|E_π(z)|² - |E_π^#(z)|² > 0` on `ℂ₊`. -/
def StrictHermiteBiehler : Prop :=
  ∀ z : ℂ, 0 < z.im →
    0 < ‖pkg.hermiteBiehlerE z‖ ^ 2 - ‖schwarzReflect pkg.hermiteBiehlerE z‖ ^ 2

/-- Schwarz reflection formula `E_π^#(z) = ξ_π(z) - i ξ_π'(z)`. -/
theorem hermiteBiehlerE_schwarzReflect (z : ℂ) :
    schwarzReflect pkg.hermiteBiehlerE z = pkg.ξ_π z - Complex.I * deriv pkg.ξ_π z := by
  have hξ : starRingEnd ℂ (pkg.ξ_π (starRingEnd ℂ z)) = pkg.ξ_π z :=
    congrFun pkg.ξ_reality z
  have hd : starRingEnd ℂ (deriv pkg.ξ_π (starRingEnd ℂ z)) = deriv pkg.ξ_π z :=
    deriv_schwarzReflect_eq pkg.ξ_diff pkg.ξ_reality z
  simp only [schwarzReflect, hermiteBiehlerE, map_add, map_mul, Complex.conj_I, hξ, hd]
  ring

/-- Exact Hermite–Biehler algebraic identity:
`|E_π(z)|² - |E_π^#(z)|² = -4 |ξ_π(z)|² Im(ξ_π'(z) / ξ_π(z))` when `ξ_π(z) ≠ 0`. -/
theorem hermiteBiehler_norm_sq_diff {z : ℂ} (hz : pkg.ξ_π z ≠ 0) :
    ‖pkg.hermiteBiehlerE z‖ ^ 2 - ‖schwarzReflect pkg.hermiteBiehlerE z‖ ^ 2 =
      -4 * ‖pkg.ξ_π z‖ ^ 2 * (deriv pkg.ξ_π z / pkg.ξ_π z).im := by
  rw [pkg.hermiteBiehlerE_schwarzReflect z]
  unfold hermiteBiehlerE
  have hsq : ∀ w : ℂ, ‖w‖ ^ 2 = Complex.normSq w := fun w => by
    rw [Complex.normSq_eq_norm_sq]
  rw [hsq, hsq]
  have hleft :
      Complex.normSq (pkg.ξ_π z + Complex.I * deriv pkg.ξ_π z) -
        Complex.normSq (pkg.ξ_π z - Complex.I * deriv pkg.ξ_π z) =
      -4 * (starRingEnd ℂ (pkg.ξ_π z) * deriv pkg.ξ_π z).im := by
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.conj_re, Complex.conj_im]
    ring
  have hnsq : Complex.normSq (pkg.ξ_π z) ≠ 0 := by
    rw [Complex.normSq_eq_norm_sq]
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hz)
  have hdiv :
      -4 * ‖pkg.ξ_π z‖ ^ 2 * (deriv pkg.ξ_π z / pkg.ξ_π z).im =
        -4 * (starRingEnd ℂ (pkg.ξ_π z) * deriv pkg.ξ_π z).im := by
    rw [hsq, Complex.div_im]
    have hre_im :
        Complex.normSq (pkg.ξ_π z) *
            ((deriv pkg.ξ_π z).im * (pkg.ξ_π z).re / Complex.normSq (pkg.ξ_π z) -
              (deriv pkg.ξ_π z).re * (pkg.ξ_π z).im / Complex.normSq (pkg.ξ_π z)) =
          (starRingEnd ℂ (pkg.ξ_π z) * deriv pkg.ξ_π z).im := by
      field_simp [hnsq]
      simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]
      ring
    calc
      -4 * Complex.normSq (pkg.ξ_π z) *
          ((deriv pkg.ξ_π z).im * (pkg.ξ_π z).re / Complex.normSq (pkg.ξ_π z) -
            (deriv pkg.ξ_π z).re * (pkg.ξ_π z).im / Complex.normSq (pkg.ξ_π z))
        = -4 * (Complex.normSq (pkg.ξ_π z) *
            ((deriv pkg.ξ_π z).im * (pkg.ξ_π z).re / Complex.normSq (pkg.ξ_π z) -
              (deriv pkg.ξ_π z).re * (pkg.ξ_π z).im / Complex.normSq (pkg.ξ_π z))) := by ring
      _ = -4 * (starRingEnd ℂ (pkg.ξ_π z) * deriv pkg.ξ_π z).im := by rw [hre_im]
  rw [hleft, hdiv]

end PackageDefs

/-- Explicit self-adjoint Hilbert–Pólya operator realization of an `AutomorphicSpectralPackage`. -/
structure AutomorphicHPRealization {ι : Type u} (pkg : AutomorphicSpectralPackage ι) where
  /-- Underlying Hilbert space `Ĥ_{HP, π} = ⊕_i ℂ^{m_π(i)}`. -/
  H : Type u
  [instNormedAddCommGroup : NormedAddCommGroup H]
  [instInnerProductSpace : InnerProductSpace ℂ H]
  [instCompleteSpace : CompleteSpace H]
  /-- Dense maximal operator domain `Dom(H_π) ⊆ H`. -/
  dom : Submodule ℂ H
  /-- Self-adjoint automorphic Hilbert–Pólya operator `H_π : Dom(H_π) → H`. -/
  T : dom →ₗ[ℂ] H
  /-- Isometric embeddings of the multiplicity eigenspaces `ℂ^{m_π(i)}` into `H`. -/
  V : ∀ i : ι, EuclideanSpace ℂ (Fin (pkg.m_π i)) →ₗᵢ[ℂ] H
  /-- Spectral probe embedding `Φ(f) = (f(γ_i) e₀)` realizing `W_π`. -/
  Φ : (ℂ → ℂ) → H
  V_mem_dom : ∀ i : ι, ∀ x : EuclideanSpace ℂ (Fin (pkg.m_π i)), V i x ∈ dom
  V_dense : ∀ v : H, (∀ i : ι, ∀ x, inner ℂ (V i x) v = 0) → v = 0
  T_symm : ∀ u v : dom, inner ℂ (T u) (v : H) = inner ℂ (u : H) (T v)
  T_sub_I_surj : ∀ w : H, ∃ u : dom, T u - Complex.I • (u : H) = w
  T_add_I_surj : ∀ w : H, ∃ u : dom, T u + Complex.I • (u : H) = w
  V_ortho : OrthogonalFamily ℂ (fun i => EuclideanSpace ℂ (Fin (pkg.m_π i))) V
  V_eig : ∀ i : ι, ∃ γ : ℝ, pkg.ξ_π (γ : ℂ) = 0 ∧
    ∀ x : EuclideanSpace ℂ (Fin (pkg.m_π i)),
      T ⟨V i x, V_mem_dom i x⟩ = (γ : ℂ) • V i x
  weil_realization :
    ∀ f ∈ pkg.Probes, ∀ g ∈ pkg.Probes, pkg.weilForm f g = inner ℂ (Φ g) (Φ f)
  probe_intertwining :
    ∀ f ∈ pkg.Probes, (fun z => z * f z) ∈ pkg.Probes →
      ∃ hf : Φ f ∈ dom, T ⟨Φ f, hf⟩ = Φ (fun z => z * f z)

attribute [instance]
  AutomorphicHPRealization.instNormedAddCommGroup
  AutomorphicHPRealization.instInnerProductSpace
  AutomorphicHPRealization.instCompleteSpace

/-- Condition (d): Existence of a self-adjoint Hilbert–Pólya realization `(H, H_π)` with
exact spectral multiplicities `m_π(i)` and Weil inner-product compatibility. -/
def SelfAdjointRealization {ι : Type u} (pkg : AutomorphicSpectralPackage ι) : Prop :=
  Nonempty (AutomorphicHPRealization pkg)

section HilbertSumHelpers
open Classical

private abbrev HPSector {ι : Type u} (pkg : AutomorphicSpectralPackage ι) (i : ι) : Type :=
  EuclideanSpace ℂ (Fin (pkg.m_π i))

private abbrev HPSpace {ι : Type u} (pkg : AutomorphicSpectralPackage ι) : Type u :=
  lp (HPSector pkg) 2

private lemma hp_ext {ι : Type u} {pkg : AutomorphicSpectralPackage ι}
    {u v : HPSpace pkg} (h : ∀ i : ι, u i = v i) : u = v :=
  lp.ext (funext h)

private lemma real_smul_eq_coe_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (r : ℝ) (x : E) : r • x = (r : ℂ) • x :=
  (algebraMap_smul ℂ r x).symm

private lemma memℓp_two_of_summable {ι : Type u} {pkg : AutomorphicSpectralPackage ι}
    {f : ∀ i : ι, HPSector pkg i} (hf : Summable fun i : ι => ‖f i‖ ^ 2) :
    Memℓp f 2 := by
  have hp2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  rw [memℓp_gen_iff hp2]
  simpa using hf

private def hpDom {ι : Type u} (pkg : AutomorphicSpectralPackage ι) :
    Submodule ℂ (HPSpace pkg) where
  carrier := { v : HPSpace pkg | Summable fun i : ι => ‖(pkg.z_pos i).re • v i‖ ^ 2 }
  zero_mem' := by simp [summable_zero]
  add_mem' {u v} hu hv := by
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun i => ?_) ((hu.add hv).mul_left 2)
    have hle1 : ‖(pkg.z_pos i).re • (u + v) i‖ ≤
        ‖(pkg.z_pos i).re • u i‖ + ‖(pkg.z_pos i).re • v i‖ := by
      rw [lp.coeFn_add, Pi.add_apply, smul_add]
      exact norm_add_le _ _
    have hsq : ‖(pkg.z_pos i).re • (u + v) i‖ ^ 2 ≤
        (‖(pkg.z_pos i).re • u i‖ + ‖(pkg.z_pos i).re • v i‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hle1 2
    nlinarith [sq_nonneg (‖(pkg.z_pos i).re • u i‖ - ‖(pkg.z_pos i).re • v i‖)]
  smul_mem' c {v} hv := by
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun i => ?_) (hv.mul_left (‖c‖ ^ 2))
    rw [lp.coeFn_smul, Pi.smul_apply, smul_comm, norm_smul, mul_pow]

private lemma mem_hpDom_iff {ι : Type u} {pkg : AutomorphicSpectralPackage ι}
    {v : HPSpace pkg} :
    v ∈ hpDom pkg ↔ Summable fun i : ι => ‖(pkg.z_pos i).re • v i‖ ^ 2 :=
  Iff.rfl

private def hpOp {ι : Type u} (pkg : AutomorphicSpectralPackage ι) :
    hpDom pkg →ₗ[ℂ] HPSpace pkg where
  toFun u := ⟨fun i : ι => (pkg.z_pos i).re • (u : HPSpace pkg) i, memℓp_two_of_summable u.2⟩
  map_add' u v := by
    refine hp_ext fun i => ?_
    change (pkg.z_pos i).re • (u + v : HPSpace pkg) i =
      (pkg.z_pos i).re • (u : HPSpace pkg) i + (pkg.z_pos i).re • (v : HPSpace pkg) i
    rw [lp.coeFn_add, Pi.add_apply, smul_add]
  map_smul' c u := by
    refine hp_ext fun i => ?_
    change (pkg.z_pos i).re • (c • (u : HPSpace pkg)) i =
      c • ((pkg.z_pos i).re • (u : HPSpace pkg) i)
    rw [lp.coeFn_smul, Pi.smul_apply, smul_comm]

private def hpEigenEmbed {ι : Type u} (pkg : AutomorphicSpectralPackage ι) (i : ι) :
    HPSector pkg i →ₗᵢ[ℂ] HPSpace pkg where
  toLinearMap := lp.lsingle 2 i
  norm_map' x := lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2) i x

private lemma hpEigenEmbed_mem_dom {ι : Type u} (pkg : AutomorphicSpectralPackage ι)
    (i : ι) (x : HPSector pkg i) : hpEigenEmbed pkg i x ∈ hpDom pkg := by
  rw [mem_hpDom_iff]
  refine summable_of_ne_finset_zero (s := {i}) fun j hj => ?_
  have hji : j ≠ i := by simpa using hj
  change ‖(pkg.z_pos j).re • (lp.single 2 i x) j‖ ^ 2 = 0
  rw [lp.coeFn_single, Pi.single_eq_of_ne hji, smul_zero, norm_zero, zero_pow two_ne_zero]

private lemma hpEigenEmbed_dense {ι : Type u} (pkg : AutomorphicSpectralPackage ι)
    (v : HPSpace pkg)
    (hv : ∀ i : ι, ∀ x : HPSector pkg i, inner ℂ (hpEigenEmbed pkg i x) v = 0) :
    v = 0 := by
  refine hp_ext fun i => ?_
  have h0 := hv i (v i)
  have h1 : inner ℂ (hpEigenEmbed pkg i (v i)) v = inner ℂ (v i) (v i) := by
    change inner ℂ (lp.single 2 i (v i)) v = inner ℂ (v i) (v i)
    exact lp.inner_single_left (𝕜 := ℂ) (G := HPSector pkg) i (v i) v
  rw [h1, inner_self_eq_norm_sq_to_K] at h0
  have hnorm0 : ‖v i‖ = 0 := by
    have hsq : (‖v i‖ : ℂ) ^ 2 = 0 := h0
    exact_mod_cast sq_eq_zero_iff.mp hsq
  exact norm_eq_zero.mp hnorm0

private lemma hpOp_symm {ι : Type u} (pkg : AutomorphicSpectralPackage ι)
    (u v : hpDom pkg) :
    inner ℂ (hpOp pkg u) (v : HPSpace pkg) = inner ℂ (u : HPSpace pkg) (hpOp pkg v) := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun i => ?_
  change inner ℂ ((pkg.z_pos i).re • (u : HPSpace pkg) i) ((v : HPSpace pkg) i) =
    inner ℂ ((u : HPSpace pkg) i) ((pkg.z_pos i).re • (v : HPSpace pkg) i)
  rw [real_smul_eq_coe_smul, real_smul_eq_coe_smul, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal]

private lemma hpEigenEmbed_ortho {ι : Type u} (pkg : AutomorphicSpectralPackage ι) :
    OrthogonalFamily ℂ (HPSector pkg) (hpEigenEmbed pkg) := by
  intro i j hij x y
  change inner ℂ (lp.single 2 i x) (lp.single 2 j y) = 0
  rw [lp.inner_single_left, lp.coeFn_single, Pi.single_eq_of_ne hij, inner_zero_right]

private lemma hpEigenEmbed_eig {ι : Type u} (pkg : AutomorphicSpectralPackage ι)
    (hgrh : pkg.GRHCondition) (i : ι) :
    ∃ γ : ℝ, pkg.ξ_π (γ : ℂ) = 0 ∧
      ∀ x : HPSector pkg i,
        hpOp pkg ⟨hpEigenEmbed pkg i x, hpEigenEmbed_mem_dom pkg i x⟩ =
          (γ : ℂ) • hpEigenEmbed pkg i x := by
  refine ⟨(pkg.z_pos i).re, ?_, ?_⟩
  · have hreal : ((pkg.z_pos i).re : ℂ) = pkg.z_pos i := by
      apply Complex.ext <;> simp [hgrh i]
    rw [hreal]
    exact (pkg.zero_iff (pkg.z_pos i)).mpr ⟨i, rfl⟩
  · intro x
    refine hp_ext fun j => ?_
    change (pkg.z_pos j).re • (lp.single 2 i x) j =
      (((pkg.z_pos i).re : ℂ) • lp.single 2 i x) j
    rw [lp.coeFn_smul, Pi.smul_apply, lp.coeFn_single]
    by_cases hji : j = i
    · subst hji
      rw [Pi.single_eq_same, real_smul_eq_coe_smul]
    · rw [Pi.single_eq_of_ne hji, smul_zero, smul_zero]

private lemma hpOp_surj_pm {ι : Type u} (pkg : AutomorphicSpectralPackage ι)
    (s : ℝ) (hs : s = 1 ∨ s = -1) (w : HPSpace pkg) :
    ∃ u : hpDom pkg, hpOp pkg u + ((s : ℂ) * Complex.I) • (u : HPSpace pkg) = w := by
  have hp2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have hs_sq : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  let coeff : ι → ℂ := fun i => (((pkg.z_pos i).re : ℂ) + (s : ℂ) * Complex.I)⁻¹
  have hden_ne : ∀ i : ι, ((pkg.z_pos i).re : ℂ) + (s : ℂ) * Complex.I ≠ 0 := by
    intro i h0
    have him : (((pkg.z_pos i).re : ℂ) + (s : ℂ) * Complex.I).im = 0 := by
      rw [h0, Complex.zero_im]
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, zero_add] at him
    rcases hs with rfl | rfl <;> norm_num at him
  have hcoeff_norm : ∀ i : ι, ‖coeff i‖ ≤ 1 := by
    intro i
    dsimp [coeff]
    rw [norm_inv]
    refine inv_le_one_of_one_le₀ ?_
    have hnsq : 1 ≤ Complex.normSq (((pkg.z_pos i).re : ℂ) + (s : ℂ) * Complex.I) := by
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
      nlinarith [sq_nonneg (pkg.z_pos i).re, hs_sq]
    rw [← Real.sqrt_one]
    simpa [Complex.norm_def] using Real.sqrt_le_sqrt hnsq
  have hre_coeff_norm : ∀ i : ι, ‖((pkg.z_pos i).re : ℂ) * coeff i‖ ≤ 1 := by
    intro i
    dsimp [coeff]
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs]
    have hden_pos : 0 < ‖((pkg.z_pos i).re : ℂ) + (s : ℂ) * Complex.I‖ :=
      norm_pos_iff.mpr (hden_ne i)
    rw [← div_eq_mul_inv, div_le_one hden_pos]
    have hsq : (pkg.z_pos i).re ^ 2 ≤
        Complex.normSq (((pkg.z_pos i).re : ℂ) + (s : ℂ) * Complex.I) := by
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
      nlinarith [hs_sq]
    simpa [Complex.norm_def, Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt hsq
  have hw_summ : Summable fun i : ι => ‖w i‖ ^ 2 := by
    simpa using (lp.memℓp w).summable hp2
  have hu_summ : Summable fun i : ι => ‖coeff i • w i‖ ^ 2 := by
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun i => ?_) hw_summ
    rw [norm_smul, mul_pow]
    have hc2 : ‖coeff i‖ ^ 2 ≤ 1 := by
      nlinarith [norm_nonneg (coeff i), hcoeff_norm i]
    exact mul_le_of_le_one_left (sq_nonneg _) hc2
  let u0 : HPSpace pkg := ⟨fun i => coeff i • w i, memℓp_two_of_summable hu_summ⟩
  have hu_dom : u0 ∈ hpDom pkg := by
    rw [mem_hpDom_iff]
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun i => ?_) hw_summ
    have hu0_i : u0 i = coeff i • w i := rfl
    rw [hu0_i, real_smul_eq_coe_smul, smul_smul, norm_smul, mul_pow]
    have hc2 : ‖((pkg.z_pos i).re : ℂ) * coeff i‖ ^ 2 ≤ 1 := by
      nlinarith [norm_nonneg (((pkg.z_pos i).re : ℂ) * coeff i), hre_coeff_norm i]
    exact mul_le_of_le_one_left (sq_nonneg _) hc2
  refine ⟨⟨u0, hu_dom⟩, hp_ext fun i => ?_⟩
  change (pkg.z_pos i).re • (coeff i • w i) + ((s : ℂ) * Complex.I) • (coeff i • w i) = w i
  rw [real_smul_eq_coe_smul, smul_smul, smul_smul, ← add_smul]
  have hcoeff_id :
      (((pkg.z_pos i).re : ℂ) * coeff i + ((s : ℂ) * Complex.I) * coeff i) = 1 := by
    dsimp [coeff]
    rw [← add_mul]
    exact mul_inv_cancel₀ (hden_ne i)
  rw [hcoeff_id, one_smul]

private def hpUnitVec {ι : Type u} (pkg : AutomorphicSpectralPackage ι) (i : ι) :
    HPSector pkg i :=
  WithLp.toLp 2 (fun _ : Fin (pkg.m_π i) => (1 : ℂ))

private lemma hpUnitVec_inner {ι : Type u} (pkg : AutomorphicSpectralPackage ι) (i : ι) :
    inner ℂ (hpUnitVec pkg i) (hpUnitVec pkg i) = (pkg.m_π i : ℂ) := by
  rw [PiLp.inner_apply]
  simp [hpUnitVec]

private lemma hpUnitVec_norm_sq {ι : Type u} (pkg : AutomorphicSpectralPackage ι) (i : ι) :
    ‖hpUnitVec pkg i‖ ^ 2 = (pkg.m_π i : ℝ) := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [hpUnitVec]

end HilbertSumHelpers

section Implications

variable {ι : Type u} (pkg : AutomorphicSpectralPackage ι)

/-- `(a) ⟹ (b)`: Under GRH, the Weil form `W_π(f, f)` is real and non-negative for all `f`. -/
theorem grh_implies_weilPositivity (hgrh : pkg.GRHCondition) : pkg.WeilPositivity := by
  intro f _
  have hterm : ∀ i : ι,
      pkg.weilTerm f f i = (((pkg.m_π i : ℝ) * ‖f (pkg.z_pos i)‖ ^ 2 : ℝ) : ℂ) := by
    intro i
    have hconj : starRingEnd ℂ (pkg.z_pos i) = pkg.z_pos i :=
      Complex.conj_eq_iff_im.mpr (hgrh i)
    unfold weilTerm
    rw [hconj, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    rfl
  have hsum : pkg.weilForm f f =
      ((∑' i : ι, (pkg.m_π i : ℝ) * ‖f (pkg.z_pos i)‖ ^ 2 : ℝ) : ℂ) := by
    unfold weilForm
    simp_rw [hterm]
    exact (RCLike.ofReal_tsum (𝕜 := ℂ)
      (fun i : ι => (pkg.m_π i : ℝ) * ‖f (pkg.z_pos i)‖ ^ 2)).symm
  rw [hsum]
  refine ⟨Complex.ofReal_im _, ?_⟩
  rw [Complex.ofReal_re]
  exact tsum_nonneg fun i => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)

/-- `(b) ⟹ (a)` (Lemma 13.2 — Converse Weil Positivity):
if `W_π(f, f) ≥ 0` on `Probes`, then every zero lies on `ℝ`. -/
theorem weilPositivity_implies_grh (hweil : pkg.WeilPositivity) : pkg.GRHCondition := by
  classical
  intro i₀
  by_contra hne
  obtain ⟨f, hf_probe, hf_real, hf_re0, hf_im0, htail_lt⟩ :=
    pkg.probes_separate_offline i₀ hne
  have hpos : 0 ≤ (pkg.weilForm f f).re := (hweil f hf_probe).2
  have hsumm_norm : Summable fun i : ι => ‖pkg.weilTerm f f i‖ :=
    pkg.probes_summable f hf_probe
  have hsumm : Summable fun i : ι => pkg.weilTerm f f i :=
    hsumm_norm.of_norm
  have hsumm_re : Summable fun i : ι => (pkg.weilTerm f f i).re :=
    Complex.reCLM.summable hsumm
  have hre_eq : (pkg.weilForm f f).re = ∑' i : ι, (pkg.weilTerm f f i).re :=
    Complex.reCLM.map_tsum hsumm
  let y : ℝ := (f (pkg.z_pos i₀)).im
  have hpair_val : ∀ i : ι, pkg.z_pos i = pkg.z_pos i₀ ∨
      pkg.z_pos i = starRingEnd ℂ (pkg.z_pos i₀) →
      (pkg.weilTerm f f i).re = -((pkg.m_π i : ℝ) * y ^ 2) := by
    intro i hi
    have hfz₀ : f (pkg.z_pos i₀) = (y : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [y, hf_re0]
    have hf_conj : f (starRingEnd ℂ (pkg.z_pos i₀)) = starRingEnd ℂ (f (pkg.z_pos i₀)) := by
      have h := congrArg (starRingEnd ℂ) (congrFun hf_real (pkg.z_pos i₀))
      simpa [schwarzReflect] using h
    unfold weilTerm
    rcases hi with h1 | h2
    · rw [h1, hf_conj, Complex.conj_conj, hfz₀]
      have hcalc : (pkg.m_π i : ℂ) * (((y : ℂ) * Complex.I) * ((y : ℂ) * Complex.I)) =
          (-((pkg.m_π i : ℝ) * y ^ 2) : ℝ) := by
        push_cast
        ring_nf
        rw [Complex.I_sq]
        ring
      rw [hcalc, Complex.ofReal_re]
    · rw [h2, Complex.conj_conj, hf_conj, hfz₀]
      have hcalc : (pkg.m_π i : ℂ) *
          (starRingEnd ℂ ((y : ℂ) * Complex.I) * starRingEnd ℂ ((y : ℂ) * Complex.I)) =
          (-((pkg.m_π i : ℝ) * y ^ 2) : ℝ) := by
        simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
        push_cast
        ring_nf
        rw [Complex.I_sq]
        ring
      rw [hcalc, Complex.ofReal_re]
  let g_pair : ι → ℝ := fun i =>
    if pkg.z_pos i = pkg.z_pos i₀ ∨ pkg.z_pos i = starRingEnd ℂ (pkg.z_pos i₀) then
      (pkg.weilTerm f f i).re
    else 0
  let g_tail : ι → ℝ := fun i =>
    if pkg.z_pos i = pkg.z_pos i₀ ∨ pkg.z_pos i = starRingEnd ℂ (pkg.z_pos i₀) then
      0
    else (pkg.weilTerm f f i).re
  let g_tail_norm : ι → ℝ := fun i =>
    if pkg.z_pos i = pkg.z_pos i₀ ∨ pkg.z_pos i = starRingEnd ℂ (pkg.z_pos i₀) then
      0
    else ‖pkg.weilTerm f f i‖
  have hsumm_tail_norm : Summable g_tail_norm := by
    refine Summable.of_nonneg_of_le (fun i => ?_) (fun i => ?_) hsumm_norm
    · dsimp [g_tail_norm]
      split_ifs <;> positivity
    · dsimp [g_tail_norm]
      split_ifs
      · exact norm_nonneg _
      · exact le_rfl
  have hsumm_tail : Summable g_tail := by
    refine Summable.of_norm_bounded hsumm_tail_norm fun i => ?_
    dsimp [g_tail, g_tail_norm]
    split_ifs
    · simp
    · exact Real.norm_eq_abs _ ▸ Complex.abs_re_le_norm _
  have hsumm_pair : Summable g_pair := by
    have hsplit : (fun i => (pkg.weilTerm f f i).re - g_tail i) = g_pair := by
      ext i
      dsimp [g_pair, g_tail]
      split_ifs <;> ring
    rw [← hsplit]
    exact hsumm_re.sub hsumm_tail
  have hpair_le_i₀ : ∑' i : ι, g_pair i ≤ -(y ^ 2) := by
    have hsplit_i₀ := hsumm_pair.tsum_eq_add_tsum_ite i₀
    rw [hsplit_i₀]
    have hi₀_mem : pkg.z_pos i₀ = pkg.z_pos i₀ ∨
        pkg.z_pos i₀ = starRingEnd ℂ (pkg.z_pos i₀) := Or.inl rfl
    have hgi₀ : g_pair i₀ = -((pkg.m_π i₀ : ℝ) * y ^ 2) := by
      dsimp [g_pair]
      split_ifs
      exact hpair_val i₀ hi₀_mem
    have hgi₀_bound : g_pair i₀ ≤ -(y ^ 2) := by
      rw [hgi₀]
      have hm1 : (1 : ℝ) ≤ (pkg.m_π i₀ : ℝ) := by exact_mod_cast (pkg.m_π i₀).pos
      nlinarith [sq_nonneg y]
    have hrest_le : (∑' i : ι, if i = i₀ then 0 else g_pair i) ≤ 0 := by
      refine tsum_nonpos fun i => ?_
      split_ifs with h
      · exact le_rfl
      · dsimp [g_pair]
        split_ifs with hp
        · rw [hpair_val i hp]
          have hm0 : (0 : ℝ) ≤ (pkg.m_π i : ℝ) := Nat.cast_nonneg _
          nlinarith [sq_nonneg y]
        · exact le_rfl
    linarith
  have htail_le : ∑' i : ι, g_tail i ≤ ∑' i : ι, g_tail_norm i := by
    refine hsumm_tail.tsum_le_tsum (fun i => ?_) hsumm_tail_norm
    dsimp [g_tail, g_tail_norm]
    split_ifs
    · exact le_rfl
    · exact Complex.re_le_norm _
  have hsum_split : (pkg.weilForm f f).re = (∑' i : ι, g_pair i) + ∑' i : ι, g_tail i := by
    rw [hre_eq, ← hsumm_pair.tsum_add hsumm_tail]
    refine tsum_congr fun i => ?_
    dsimp [g_pair, g_tail]
    split_ifs <;> ring
  have hlt : (pkg.weilForm f f).re < 0 := by
    rw [hsum_split]
    have h1 : ∑' i : ι, g_tail_norm i < y ^ 2 := htail_lt
    linarith
  linarith

/-- `(a) ⟹ (c)`: Under GRH, Hadamard's log-derivative formula on `ℂ₊` together with `Nonempty ι`
and the Hermite–Biehler norm identity implies `StrictHermiteBiehler`. -/
theorem grh_implies_strictHermiteBiehler (hgrh : pkg.GRHCondition) :
    pkg.StrictHermiteBiehler := by
  intro z hz
  have hξ_ne : pkg.ξ_π z ≠ 0 := by
    intro h0
    have him := (pkg.grhCondition_iff_zeros_real.mp hgrh) z h0
    linarith
  obtain ⟨hsumm, hlog⟩ := pkg.hadamard_log_deriv_im hgrh z hz
  obtain ⟨i₀⟩ := pkg.nonempty_zeros
  have hterm_pos : ∀ i : ι, 0 < (pkg.m_π i : ℝ) * z.im / ‖z - pkg.z_pos i‖ ^ 2 := by
    intro i
    have hm : (0 : ℝ) < (pkg.m_π i : ℝ) := by exact_mod_cast (pkg.m_π i).pos
    have hne : z - pkg.z_pos i ≠ 0 := by
      intro h0
      have him : (z - pkg.z_pos i).im = 0 := by rw [h0, Complex.zero_im]
      rw [Complex.sub_im, hgrh i, sub_zero] at him
      linarith
    have hnorm_pos : 0 < ‖z - pkg.z_pos i‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
    exact div_pos (mul_pos hm hz) hnorm_pos
  have htsum_pos : 0 < ∑' i : ι, (pkg.m_π i : ℝ) * z.im / ‖z - pkg.z_pos i‖ ^ 2 :=
    hsumm.tsum_pos (fun i => (hterm_pos i).le) i₀ (hterm_pos i₀)
  have hlog_neg : (deriv pkg.ξ_π z / pkg.ξ_π z).im < 0 := by
    rw [hlog]
    linarith
  rw [pkg.hermiteBiehler_norm_sq_diff hξ_ne]
  have hξnorm : 0 < ‖pkg.ξ_π z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hξ_ne)
  nlinarith

/-- `(c) ⟹ (a)`: Strict Hermite–Biehler positivity on `ℂ₊` forces all zeros of `ξ_π` onto `ℝ`. -/
theorem strictHermiteBiehler_implies_grh (hhb : pkg.StrictHermiteBiehler) :
    pkg.GRHCondition := by
  rw [pkg.grhCondition_iff_zeros_real]
  intro w hw
  by_contra him
  rcases lt_trichotomy w.im 0 with hneg | hzero | hpos
  · have hw_conj_im : 0 < (starRingEnd ℂ w).im := by
      simp only [Complex.conj_im]
      linarith
    have hw_conj_zero : pkg.ξ_π (starRingEnd ℂ w) = 0 := by
      have h := congrFun pkg.ξ_reality w
      simp only [schwarzReflect] at h
      rw [hw] at h
      exact (map_eq_zero (starRingEnd ℂ)).mp h
    have hE_eq :
        ‖pkg.hermiteBiehlerE (starRingEnd ℂ w)‖ =
          ‖schwarzReflect pkg.hermiteBiehlerE (starRingEnd ℂ w)‖ := by
      rw [pkg.hermiteBiehlerE_schwarzReflect (starRingEnd ℂ w)]
      simp only [hermiteBiehlerE, hw_conj_zero, zero_add, zero_sub, norm_neg]
    have hlt := hhb (starRingEnd ℂ w) hw_conj_im
    rw [hE_eq, sub_self] at hlt
    exact lt_irrefl 0 hlt
  · exact him hzero
  · have hE_eq : ‖pkg.hermiteBiehlerE w‖ = ‖schwarzReflect pkg.hermiteBiehlerE w‖ := by
      rw [pkg.hermiteBiehlerE_schwarzReflect w]
      simp only [hermiteBiehlerE, hw, zero_add, zero_sub, norm_neg]
    have hlt := hhb w hpos
    rw [hE_eq, sub_self] at hlt
    exact lt_irrefl 0 hlt

/-- `(a) ⟹ (d)`: Under GRH, construct the direct-sum Hilbert space
`H := lp (fun i : ι => EuclideanSpace ℂ (Fin (pkg.m_π i))) 2` together with the unbounded
self-adjoint operator `H_π` (`Ran(H_π ± iI) = H`), exact multiplicity eigenspaces, and
Weil inner-product realization `Φ`. -/
theorem grh_implies_selfAdjointRealization (hgrh : pkg.GRHCondition) :
    pkg.SelfAdjointRealization := by
  classical
  have hp2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have hT_sub : ∀ w : HPSpace pkg,
      ∃ u : hpDom pkg, hpOp pkg u - Complex.I • (u : HPSpace pkg) = w := by
    intro w
    obtain ⟨u, hu⟩ := hpOp_surj_pm pkg (-1) (Or.inr rfl) w
    refine ⟨u, ?_⟩
    simpa [sub_eq_add_neg, neg_smul] using hu
  have hT_add : ∀ w : HPSpace pkg,
      ∃ u : hpDom pkg, hpOp pkg u + Complex.I • (u : HPSpace pkg) = w := by
    intro w
    obtain ⟨u, hu⟩ := hpOp_surj_pm pkg 1 (Or.inl rfl) w
    refine ⟨u, ?_⟩
    simpa using hu
  have hprobe_mem : ∀ f ∈ pkg.Probes,
      Memℓp (fun i : ι => f (pkg.z_pos i) • hpUnitVec pkg i) 2 := by
    intro f hf
    refine memℓp_two_of_summable ?_
    have hsumm_norm := pkg.probes_summable f hf
    have hterm_eq : ∀ i : ι,
        ‖f (pkg.z_pos i) • hpUnitVec pkg i‖ ^ 2 =
          ‖(pkg.m_π i : ℂ) *
            (f (pkg.z_pos i) * starRingEnd ℂ (f (starRingEnd ℂ (pkg.z_pos i))))‖ := by
      intro i
      have hconj : starRingEnd ℂ (pkg.z_pos i) = pkg.z_pos i :=
        Complex.conj_eq_iff_im.mpr (hgrh i)
      rw [norm_smul, mul_pow, hpUnitVec_norm_sq pkg i, hconj, norm_mul, norm_mul,
        Complex.norm_natCast, Complex.norm_conj, ← pow_two]
      ring
    simp_rw [hterm_eq]
    exact hsumm_norm
  let Φ : (ℂ → ℂ) → HPSpace pkg := fun f =>
    if hf : f ∈ pkg.Probes then
      ⟨fun i => f (pkg.z_pos i) • hpUnitVec pkg i, hprobe_mem f hf⟩
    else 0
  have hΦ_eq : ∀ f (hf : f ∈ pkg.Probes) (i : ι),
      (Φ f) i = f (pkg.z_pos i) • hpUnitVec pkg i := by
    intro f hf i
    have h1 : Φ f = ⟨fun j => f (pkg.z_pos j) • hpUnitVec pkg j, hprobe_mem f hf⟩ :=
      dite_eq_left_of_eq_true (eq_true hf)
    rw [h1]
  have hweil_real : ∀ f ∈ pkg.Probes, ∀ g ∈ pkg.Probes,
      pkg.weilForm f g = inner ℂ (Φ g) (Φ f) := by
    intro f hf g hg
    rw [lp.inner_eq_tsum]
    unfold weilForm weilTerm
    refine tsum_congr fun i => ?_
    have hconj : starRingEnd ℂ (pkg.z_pos i) = pkg.z_pos i :=
      Complex.conj_eq_iff_im.mpr (hgrh i)
    rw [hΦ_eq f hf i, hΦ_eq g hg i, hconj, inner_smul_left, inner_smul_right,
      hpUnitVec_inner pkg i]
    ring
  have hintertwine : ∀ f ∈ pkg.Probes, (fun z => z * f z) ∈ pkg.Probes →
      ∃ hf : Φ f ∈ hpDom pkg, hpOp pkg ⟨Φ f, hf⟩ = Φ (fun z => z * f z) := by
    intro f hf hzf
    have hcoord : ∀ i : ι,
        (pkg.z_pos i).re • (Φ f) i = (Φ (fun z => z * f z)) i := by
      intro i
      rw [hΦ_eq f hf i, hΦ_eq (fun z => z * f z) hzf i]
      have hz_real : ((pkg.z_pos i).re : ℂ) = pkg.z_pos i := by
        apply Complex.ext <;> simp [hgrh i]
      rw [real_smul_eq_coe_smul, smul_smul, hz_real]
    have hsumm_zf : Summable fun i : ι => ‖(Φ (fun z => z * f z)) i‖ ^ 2 := by
      simpa using (lp.memℓp (Φ (fun z => z * f z))).summable hp2
    have hdom_f : Φ f ∈ hpDom pkg := by
      rw [mem_hpDom_iff]
      refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun i => ?_) hsumm_zf
      rw [hcoord i]
    refine ⟨hdom_f, hp_ext fun i => ?_⟩
    exact hcoord i
  exact ⟨{
    H := HPSpace pkg
    dom := hpDom pkg
    T := hpOp pkg
    V := hpEigenEmbed pkg
    Φ := Φ
    V_mem_dom := hpEigenEmbed_mem_dom pkg
    V_dense := hpEigenEmbed_dense pkg
    T_symm := hpOp_symm pkg
    T_sub_I_surj := hT_sub
    T_add_I_surj := hT_add
    V_ortho := hpEigenEmbed_ortho pkg
    V_eig := hpEigenEmbed_eig pkg hgrh
    weil_realization := hweil_real
    probe_intertwining := hintertwine
  }⟩

/-- `(d) ⟹ (b)`: Any self-adjoint Hilbert–Pólya realization implies Weil positivity
on `Probes` via `W_π(f, f) = ⟪Φ f, Φ f⟫ = ‖Φ f‖² ≥ 0`. -/
theorem selfAdjointRealization_implies_weilPositivity
    (hsa : pkg.SelfAdjointRealization) : pkg.WeilPositivity := by
  obtain ⟨r⟩ := hsa
  intro f hf
  rw [r.weil_realization f hf f hf]
  refine ⟨Complex.conj_eq_iff_im.mp (inner_conj_symm (r.Φ f) (r.Φ f)), ?_⟩
  change 0 ≤ RCLike.re (inner ℂ (r.Φ f) (r.Φ f))
  rw [inner_self_eq_norm_sq]
  exact sq_nonneg _

end Implications

/-- **Theorem 13.4 (Conditional `GL_d` Automorphic 4-Way Hilbert–Pólya Equivalence)**:
For any (possibly non-self-dual) unitary cuspidal automorphic representation `π` on `GL_d(𝔸_ℚ)`
packaged as `AutomorphicSpectralPackage`, the following four properties are equivalent:
1. Generalized Inequality (M) / GRH (`GRHCondition`)
2. Selberg–Rudnick–Sarnak–Weil positivity (`WeilPositivity`)
3. Strict Hermite–Biehler positivity on `ℂ₊` (`StrictHermiteBiehler`)
4. Self-adjoint Hilbert–Pólya operator realization with exact multiplicities (`SelfAdjointRealization`). -/
theorem gl_d_automorphic_hilbert_polya_tfae {ι : Type*}
    (pkg : AutomorphicSpectralPackage ι) :
    List.TFAE
      [pkg.GRHCondition,
       pkg.WeilPositivity,
       pkg.StrictHermiteBiehler,
       pkg.SelfAdjointRealization] := by
  tfae_have 1 → 2 := pkg.grh_implies_weilPositivity
  tfae_have 2 → 1 := pkg.weilPositivity_implies_grh
  tfae_have 1 → 3 := pkg.grh_implies_strictHermiteBiehler
  tfae_have 3 → 1 := pkg.strictHermiteBiehler_implies_grh
  tfae_have 1 → 4 := pkg.grh_implies_selfAdjointRealization
  tfae_have 4 → 2 := pkg.selfAdjointRealization_implies_weilPositivity
  tfae_finish

end AutomorphicSpectralPackage

end HilbertPolyaAlpoge

end
