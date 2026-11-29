-- Modified in the Hilbert–Pólya edition to add the spectral realization and conjecture statements.
import Mathlib

def RiemannZetaZerosOnLine : Prop :=
  ∀ s : ℂ, riemannZeta s = 0 → (¬∃ n : ℕ, s = -2 * ((n : ℂ) + 1)) → s ≠ 1 → s.re = 1 / 2

def DirichletLNonvanishingRightOfHalf : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0

def DirichletLZerosOnLine : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2

def PrimitiveDirichletLZerosOnLine : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ.IsPrimitive →
    ∀ s : ℂ, 0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2

def IsNontrivialZetaZero (s : ℂ) : Prop :=
  riemannZeta s = 0 ∧ (¬∃ n : ℕ, s = -2 * ((n : ℂ) + 1)) ∧ s ≠ 1

def IsHilbertPolyaRealization (f : ℂ → ℂ) (P : ℂ → Prop)
    (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (D : Submodule ℂ H) (T : D →ₗ[ℂ] H) : Prop :=
  Dense (D : Set H) ∧
  (∀ u v : D, inner ℂ (T u) (v : H) = inner ℂ (u : H) (T v)) ∧
  Function.Surjective (fun u : D => T u + Complex.I • (u : H)) ∧
  Function.Surjective (fun u : D => T u - Complex.I • (u : H)) ∧
  (∀ s : ℂ, P s ↔ ∃ (z : ℂ) (v : D), v ≠ 0 ∧ T v = z • (v : H) ∧ s = 1 / 2 + Complex.I * z) ∧
  (∀ z : ℂ, P (1 / 2 + Complex.I * z) →
    Module.finrank ℂ (LinearMap.ker (T - z • D.subtype)) =
      analyticOrderNatAt f (1 / 2 + Complex.I * z))

def HilbertPolyaConjecture : Prop :=
  ∃ (H : Type) (iN : NormedAddCommGroup H) (iI : InnerProductSpace ℂ H) (iC : CompleteSpace H),
    letI := iN; letI := iI; letI := iC
    ∃ (D : Submodule ℂ H) (T : D →ₗ[ℂ] H),
      IsHilbertPolyaRealization riemannZeta IsNontrivialZetaZero H D T

def GeneralizedHilbertPolyaConjecture : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N),
    ∃ (H : Type) (iN : NormedAddCommGroup H) (iI : InnerProductSpace ℂ H) (iC : CompleteSpace H),
      letI := iN; letI := iI; letI := iC
      ∃ (D : Submodule ℂ H) (T : D →ₗ[ℂ] H),
        IsHilbertPolyaRealization (DirichletCharacter.LFunction χ)
          (fun s => 0 < s.re ∧ s.re < 1 ∧ DirichletCharacter.LFunction χ s = 0) H D T
