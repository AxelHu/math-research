module

public import Mathlib.Algebra.Category.Grp.Injective
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Module.BigOperators

@[expose] public section

/-!
# Extending the phase from an integral lattice

All weights here are integers. A divisible target permits extension
from the image of the incidence map to the full ambient lattice,
even if that image is not saturated.
-/

namespace PhaseDetection.Local

variable {A B C V : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

/-- Descend along a homomorphism of lattices, then extend by divisibility. -/
theorem extend [IsDivisibleBy A ℕ] (f : B →ₗ[ℤ] C) (g : B →ₗ[ℤ] A)
    (hker : LinearMap.ker f ≤ LinearMap.ker g) :
    ∃ h : C →ₗ[ℤ] A, ∀ b, h (f b) = g b := by
  let descent := (LinearMap.ker f).liftQ g hker
  let onRange := descent.comp f.quotKerEquivRange.symm.toLinearMap
  obtain ⟨h, he⟩ := (Module.Baer.of_isDivisibleBy A).extension_property
    (LinearMap.range f).subtype (Submodule.subtype_injective _) onRange
  refine ⟨h, fun b => ?_⟩
  have eq := DFunLike.congr_fun he (⟨f b, b, rfl⟩ : LinearMap.range f)
  change h (f b) = descent (f.quotKerEquivRange.symm ⟨f b, _⟩) at eq
  rw [f.quotKerEquivRange_symm_apply_image b ⟨b,rfl⟩] at eq
  exact eq

variable [Fintype V]

/-- The linear map specified by a function on the generators. -/
def weighted (f : V → A) : (V → ℤ) →ₗ[ℤ] A where
  toFun z := ∑ x, z x • f x
  map_add' z w := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' u z := by
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.smul_sum, mul_smul]

theorem weighted_apply (f : V → A) (z : V → ℤ) :
    weighted f z = ∑ x, z x • f x := rfl

theorem weighted_single [DecidableEq V] (f : V → A) (x : V) :
    weighted f (Pi.single x 1) = f x := by
  rw [weighted_apply, Finset.sum_eq_single x]
  · simp
  · intro y _ hne
    rw [Pi.single_eq_of_ne hne, zero_smul]
  · simp

/-- A sufficient condition for a pointwise factorization through the
integer incidence vectors. -/
theorem factor [IsDivisibleBy A ℕ] (r : V → B) (f : V → A)
    (h : ∀ z, weighted r z = 0 → weighted f z = 0) :
    ∃ g : B →ₗ[ℤ] A, ∀ x, f x = g (r x) := by
  classical
  obtain ⟨g, hg⟩ := extend (weighted r) (weighted f) (fun z hz => h z hz)
  refine ⟨g, fun x => ?_⟩
  simpa only [weighted_single] using (hg (Pi.single x 1)).symm

end PhaseDetection.Local
