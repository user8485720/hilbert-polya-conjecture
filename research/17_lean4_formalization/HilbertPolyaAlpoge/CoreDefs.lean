module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp

@[expose] public section

/-!
# Shared Conventions and Core Definitions (`HilbertPolyaAlpoge.CoreDefs`)

Implements the unified mathematical conventions from `00_shared_spec/CONVENTIONS.md`:
* Spectral coordinate `s = 1 / 2 + i * z` (`spectralS`, inverse `spectralZ`), mapping critical-line
  zeros `re s = 1 / 2` to `im z = 0` and preserving orientation under `D_χ = +i d/dx`.
* Schwarz reflection `f^#(z) := starRingEnd ℂ (f (starRingEnd ℂ z))` and reality criteria.
* Canonical `2 × 2` real symplectic matrix `J₂` and Pauli matrices `σz, σx` together with their
  Clifford/Lie algebra relations used in KGL canonical systems, `L²` Dirac operators, and Witten SUSY.
* Unitary translation `(translate t h)(x) = h(x - t)`, involution `(invol h)(x) = conj(h(-x))`, and
  positive dilation generator `dilationGen h x = I * deriv h x`.
-/

noncomputable section

open Complex Matrix

namespace HilbertPolyaAlpoge

/-! ## 1. Spectral Coordinate `s = 1 / 2 + I * z` -/

/-- Spectral change of variables `s = 1 / 2 + i * z`, placing critical-line zeros on `ℝ`. -/
def spectralS (z : ℂ) : ℂ := (1 / 2 : ℂ) + Complex.I * z

/-- Inverse spectral coordinate `z = (s - 1 / 2) / i`. -/
def spectralZ (s : ℂ) : ℂ := (s - (1 / 2 : ℂ)) / Complex.I

@[simp]
theorem spectralS_spectralZ (s : ℂ) : spectralS (spectralZ s) = s := by
  unfold spectralS spectralZ
  have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
  field_simp [hI]
  ring

@[simp]
theorem spectralZ_spectralS (z : ℂ) : spectralZ (spectralS z) = z := by
  unfold spectralS spectralZ
  have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
  field_simp [hI]
  ring

@[simp]
theorem re_spectralS (z : ℂ) : (spectralS z).re = 1 / 2 - z.im := by
  simp [spectralS]
  ring

@[simp]
theorem im_spectralS (z : ℂ) : (spectralS z).im = z.re := by
  simp [spectralS]

@[simp]
theorem re_spectralZ (s : ℂ) : (spectralZ s).re = s.im := by
  simp [spectralZ, div_I]

@[simp]
theorem im_spectralZ (s : ℂ) : (spectralZ s).im = -(s.re - 1 / 2) := by
  simp [spectralZ, div_I]

theorem spectralS_re_eq_half_iff (z : ℂ) : (spectralS z).re = 1 / 2 ↔ z.im = 0 := by
  rw [re_spectralS]
  constructor <;> intro h <;> linarith

theorem spectralZ_im_eq_zero_iff (s : ℂ) : (spectralZ s).im = 0 ↔ s.re = 1 / 2 := by
  rw [im_spectralZ]
  constructor <;> intro h <;> linarith

theorem spectralS_criticalStrip_iff (z : ℂ) :
    0 < (spectralS z).re ∧ (spectralS z).re < 1 ↔ |z.im| < 1 / 2 := by
  rw [re_spectralS, abs_lt]
  constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith

@[simp]
theorem one_sub_spectralS (z : ℂ) : 1 - spectralS z = spectralS (-z) := by
  unfold spectralS
  ring

@[simp]
theorem starRingEnd_spectralS (z : ℂ) :
    starRingEnd ℂ (spectralS (starRingEnd ℂ z)) = 1 - spectralS z := by
  unfold spectralS
  apply Complex.ext
  · simp [sub_eq_add_neg]; ring
  · simp [sub_eq_add_neg]

/-! ## 2. Schwarz Reflection `f^#(z) = conj (f (conj z))` -/

/-- Schwarz reflection `f^#(z) = \overline{f(\overline{z})}`. -/
def schwarzReflect (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  starRingEnd ℂ (f (starRingEnd ℂ z))

@[simp]
theorem schwarzReflect_apply (f : ℂ → ℂ) (z : ℂ) :
    schwarzReflect f z = starRingEnd ℂ (f (starRingEnd ℂ z)) := rfl

@[simp]
theorem schwarzReflect_involutive (f : ℂ → ℂ) :
    schwarzReflect (schwarzReflect f) = f := by
  ext z
  simp [schwarzReflect]

theorem schwarzReflect_add (f g : ℂ → ℂ) :
    schwarzReflect (fun z => f z + g z) = fun z => schwarzReflect f z + schwarzReflect g z := by
  ext z
  simp [schwarzReflect]

theorem schwarzReflect_sub (f g : ℂ → ℂ) :
    schwarzReflect (fun z => f z - g z) = fun z => schwarzReflect f z - schwarzReflect g z := by
  ext z
  simp [schwarzReflect]

theorem schwarzReflect_mul (f g : ℂ → ℂ) :
    schwarzReflect (fun z => f z * g z) = fun z => schwarzReflect f z * schwarzReflect g z := by
  ext z
  simp [schwarzReflect]

theorem schwarzReflect_div (f g : ℂ → ℂ) :
    schwarzReflect (fun z => f z / g z) = fun z => schwarzReflect f z / schwarzReflect g z := by
  ext z
  simp [schwarzReflect]

theorem schwarzReflect_neg (f : ℂ → ℂ) :
    schwarzReflect (fun z => -f z) = fun z => -schwarzReflect f z := by
  ext z
  simp [schwarzReflect]

theorem im_eq_zero_of_schwarzReflect_eq {f : ℂ → ℂ} (hf : schwarzReflect f = f) (x : ℝ) :
    (f x).im = 0 := by
  have h1 : starRingEnd ℂ (f x) = f x := by
    have hx : schwarzReflect f (x : ℂ) = f (x : ℂ) := congrFun hf x
    simpa [schwarzReflect] using hx
  exact Complex.conj_eq_iff_im.mp h1

/-! ## 3. Canonical `2 × 2` Symplectic & Pauli Matrices -/

/-- Canonical symplectic matrix `J = !![0, -1; 1, 0]`. -/
def J₂ : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]

/-- Pauli matrix `σ_z = !![1, 0; 0, -1]`. -/
def σz : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]

/-- Pauli matrix `σ_x = !![0, 1; 1, 0]`. -/
def σx : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]

/-- Complexified symplectic matrix `J₂`. -/
def J₂ℂ : Matrix (Fin 2) (Fin 2) ℂ := J₂.map ((↑) : ℝ → ℂ)

/-- Complexified Pauli matrix `σ_z`. -/
def σzℂ : Matrix (Fin 2) (Fin 2) ℂ := σz.map ((↑) : ℝ → ℂ)

/-- Complexified Pauli matrix `σ_x`. -/
def σxℂ : Matrix (Fin 2) (Fin 2) ℂ := σx.map ((↑) : ℝ → ℂ)

@[simp]
theorem J₂_sq : J₂ * J₂ = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [J₂, Matrix.mul_apply, Fin.sum_univ_two]

@[simp]
theorem J₂_transpose : J₂ᵀ = -J₂ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [J₂]

@[simp]
theorem J₂_mul_transpose : J₂ * J₂ᵀ = 1 := by
  rw [J₂_transpose, Matrix.mul_neg, J₂_sq, neg_neg]

@[simp]
theorem J₂_transpose_mul : J₂ᵀ * J₂ = 1 := by
  rw [J₂_transpose, Matrix.neg_mul, J₂_sq, neg_neg]

@[simp]
theorem J₂_det : Matrix.det J₂ = 1 := by
  simp [J₂, Matrix.det_fin_two]

@[simp]
theorem J₂_trace : Matrix.trace J₂ = 0 := by
  simp [J₂, Matrix.trace, Fin.sum_univ_two]

@[simp]
theorem σz_sq : σz * σz = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [σz, Matrix.mul_apply, Fin.sum_univ_two]

@[simp]
theorem σx_sq : σx * σx = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [σx, Matrix.mul_apply, Fin.sum_univ_two]

@[simp]
theorem σz_transpose : σzᵀ = σz := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [σz]

@[simp]
theorem σx_transpose : σxᵀ = σx := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [σx]

@[simp]
theorem σz_trace : Matrix.trace σz = 0 := by
  simp [σz, Matrix.trace, Fin.sum_univ_two]

@[simp]
theorem σx_trace : Matrix.trace σx = 0 := by
  simp [σx, Matrix.trace, Fin.sum_univ_two]

@[simp]
theorem J₂_mul_σz : J₂ * σz = σx := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [J₂, σz, σx, Matrix.mul_apply, Fin.sum_univ_two]

@[simp]
theorem σz_mul_J₂ : σz * J₂ = -σx := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [J₂, σz, σx, Matrix.mul_apply, Fin.sum_univ_two]

@[simp]
theorem J₂_mul_σx : J₂ * σx = -σz := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [J₂, σz, σx, Matrix.mul_apply, Fin.sum_univ_two]

@[simp]
theorem σx_mul_J₂ : σx * J₂ = σz := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [J₂, σz, σx, Matrix.mul_apply, Fin.sum_univ_two]

theorem σz_mul_σx : σz * σx = -J₂ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [J₂, σz, σx, Matrix.mul_apply, Fin.sum_univ_two]

theorem σx_mul_σz : σx * σz = J₂ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [J₂, σz, σx, Matrix.mul_apply, Fin.sum_univ_two]

@[simp]
theorem pauli_anticomm : σz * σx + σx * σz = 0 := by
  rw [σz_mul_σx, σx_mul_σz, neg_add_cancel]

@[simp]
theorem J₂ℂ_sq : J₂ℂ * J₂ℂ = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [J₂ℂ, J₂, Matrix.mul_apply, Fin.sum_univ_two]

@[simp]
theorem J₂ℂ_conjTranspose : J₂ℂᴴ = -J₂ℂ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [J₂ℂ, J₂]

@[simp]
theorem J₂ℂ_mul_conjTranspose : J₂ℂ * J₂ℂᴴ = 1 := by
  rw [J₂ℂ_conjTranspose, Matrix.mul_neg, J₂ℂ_sq, neg_neg]

/-! ## 4. Test-Function Involution, Translation, and Dilation Generator -/

/-- Test-function involution `h^*(x) = \overline{h(-x)}` on `ℝ → ℂ`. -/
def invol (h : ℝ → ℂ) (x : ℝ) : ℂ := starRingEnd ℂ (h (-x))

/-- Unitary translation `(U_t h)(x) = h(x - t)` on `ℝ → ℂ`. -/
def translate (t : ℝ) (h : ℝ → ℂ) (x : ℝ) : ℂ := h (x - t)

/-- Even spatial parity reflection `h^∨(x) = h(-x)`. -/
def reflectEven (h : ℝ → ℂ) (x : ℝ) : ℂ := h (-x)

/-- Self-adjoint dilation/momentum generator `D_χ h = +i h'` matching `e^{+izx}` Fourier kernel. -/
def dilationGen (h : ℝ → ℂ) (x : ℝ) : ℂ := Complex.I * deriv h x

@[simp]
theorem invol_apply (h : ℝ → ℂ) (x : ℝ) : invol h x = starRingEnd ℂ (h (-x)) := rfl

@[simp]
theorem translate_apply (t : ℝ) (h : ℝ → ℂ) (x : ℝ) : translate t h x = h (x - t) := rfl

@[simp]
theorem invol_invol (h : ℝ → ℂ) : invol (invol h) = h := by
  ext x
  simp [invol]

@[simp]
theorem translate_zero (h : ℝ → ℂ) : translate 0 h = h := by
  ext x
  simp [translate]

theorem translate_translate (s t : ℝ) (h : ℝ → ℂ) :
    translate s (translate t h) = translate (s + t) h := by
  ext x
  simp [translate, sub_sub]

theorem invol_translate (t : ℝ) (h : ℝ → ℂ) :
    invol (translate t h) = translate (-t) (invol h) := by
  ext x
  simp [invol, translate, sub_eq_add_neg, add_comm]

theorem deriv_translate {t : ℝ} {h : ℝ → ℂ} (x : ℝ) :
    deriv (translate t h) x = deriv h (x - t) := by
  change deriv (fun y => h (y - t)) x = deriv h (x - t)
  by_cases hd : DifferentiableAt ℝ h (x - t)
  · have hlin : HasDerivAt (fun y : ℝ => y - t) 1 x := (hasDerivAt_id x).sub_const t
    have hcomp := hd.hasDerivAt.scomp x hlin
    simpa [Function.comp_def] using hcomp.deriv
  · have hd' : ¬ DifferentiableAt ℝ (fun y : ℝ => h (y - t)) x := by
      rwa [differentiableAt_comp_sub_const]
    rw [deriv_zero_of_not_differentiableAt hd, deriv_zero_of_not_differentiableAt hd']

theorem dilationGen_translate (t : ℝ) (h : ℝ → ℂ) :
    dilationGen (translate t h) = translate t (dilationGen h) := by
  ext x
  simp only [dilationGen, translate_apply, deriv_translate]

end HilbertPolyaAlpoge

end
