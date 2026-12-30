module
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Tactic.Ring

/-!
# The Euler correction in graded local duality
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Shift

open Finset

namespace Residue

variable {ι : Type*} [Fintype ι] {R : Type*} [CommRing R]

/-- Coefficients in the x-variables. The y-variables are kept in R.
Allow arbitrary coefficient functions: all operations here are local
in the exponent, with no multiplication of two infinite series. -/
abbrev Series (ι R : Type*) := (ι → ℤ) → R

def eigen (c : ι → R) (e : ι → ℤ) : R := ∑ i, c i * (e i : R)

def euler (c : ι → R) (f : Series ι R) : Series ι R :=
  fun e => eigen c e * f e

def translate (a : ι → ℤ) (f : Series ι R) : Series ι R :=
  fun e => f (e - a)

def residue (f : Series ι R) : R := f (fun _ => -1)

/-- Commutator with an arbitrary Laurent monomial. -/
theorem leibniz (c : ι → R) (a : ι → ℤ) (f : Series ι R) :
    euler c (translate a f) =
      translate a (euler c f) + eigen c a • translate a f := by
  funext e
  simp only [euler, translate, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    eigen, Pi.sub_apply, Int.cast_sub, mul_sub, sum_sub_distrib]
  ring

/-- The residue is taken at exponent -1 in every length variable. -/
theorem divergence (c : ι → R) (f : Series ι R) :
    residue (euler c f) = -(∑ i, c i) * residue f := by
  simp [residue, euler, eigen]

variable {M : Type*} [AddCommGroup M] [Module R M]

def dualAction (c : ι → R) (D : M → M) (φ : M →ₗ[R] Series ι R) (z : M) :
    Series ι R := φ (D z) - euler c (φ z)

/-- The formal transpose of φD - Dφ has a *positive* character term. -/
theorem transpose (c : ι → R) (D : M → M) (φ : M →ₗ[R] Series ι R) (z : M) :
    residue (dualAction c D φ z) = residue (φ (D z + (∑ i, c i) • z)) := by
  have h : ∀ f g : Series ι R, residue (f - g) = residue f - residue g := fun _ _ => rfl
  rw [dualAction, h, divergence, map_add, map_smul]
  simp [residue]

/-- The correction is unaffected by truncation along a coordinate where
the Euler weight vanishes. -/
theorem commutes (c : ι → R) (a : ι → ℤ) (h : ∀ i, a i ≠ 0 → c i = 0)
    (f : Series ι R) : euler c (translate a f) = translate a (euler c f) := by
  have zero : eigen c a = 0 := by
    apply sum_eq_zero
    intro i _
    by_cases hi : a i = 0
    · simp [hi]
    · simp [h i hi]
  rw [leibniz, zero, zero_smul, add_zero]

end Residue

end Shift

end
end CommutingLifts
