module
public import CommutingLifts.ChromaticSliceCycleDual
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The exceptional binary group and the complete highest-degree classification
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace ChromaticSlice

open Finset
open scoped Classical

variable {V : Type*} [Fintype V] [LinearOrder V] {G : Graph V} {N : ℕ}

/-- The noncanonical isomorphism to the cycle space follows from the
canonical dual description. Its finite dimension follows from the same
description, without enumerating any label assignments. -/
def exceptionalEquiv (G : Graph V) : Coker G 2 1 ≃+ triangleCycles G := by
  let C := Coker G 2 1
  letI : Module (ZMod 2) C := AddCommGroup.zmodModule (fun x ↦ by
    rw [two_smul]; exact coker_double x)
  let e : (C →+ ZMod 2) ≃+ (C →ₗ[ℤ] ZMod 2) :=
    { toFun := AddMonoidHom.toIntLinearMap
      invFun := LinearMap.toAddMonoidHom
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  let d : Module.Dual (ZMod 2) C ≃+ triangleCycles G :=
    (AddMonoidHom.toZModLinearMapEquiv 2).symm.trans (e.trans (cycleDual G))
  haveI : Finite (Module.Dual (ZMod 2) C) := Finite.of_injective d d.injective
  haveI : Module.Finite (ZMod 2) C :=
    (Module.finite_dual_iff _).mp Module.Finite.of_finite
  exact (Module.finBasis (ZMod 2) C).toDualEquiv.toAddEquiv.trans d

/-- The number of binary coordinates at `m=4`. -/
def cycleNullity (G : Graph V) := Module.finrank (ZMod 2) (triangleCycles G)

def exceptionalCoordinates (G : Graph V) :
    Coker G 2 1 ≃+ (Fin (cycleNullity G) → ZMod 2) :=
  (exceptionalEquiv G).trans (Module.finBasis (ZMod 2) (triangleCycles G)).equivFun.toAddEquiv

theorem small_surjective (G : Graph V) (hN : N ≤ 1) :
    Function.Surjective (first G N 1) := by
  apply surj_of_classes
  intro e
  have hh := e.weight
  rw [total_zero (a := e.b) (by omega)]
  exact cls_empty _ _ _ _

/-- One complete case split for the higher group. The even and
exceptional cases return actual additive equivalences in the two
constructions above. -/
theorem higher_cases (G : Graph V) (N : ℕ) :
    (N = 2 ∧ Nonempty (Coker G N 1 ≃+ (Fin (cycleNullity G) → ZMod 2))) ∨
    (4 ≤ N ∧ N%2=0 ∧ Nonempty (Coker G N 1 ≃+ (Quad G → ZMod 2))) ∨
    ((N ≤ 1 ∨ N%2=1) ∧ Function.Surjective (first G N 1)) := by
  by_cases hN : N ≤ 1
  · exact Or.inr (Or.inr ⟨Or.inl hN,small_surjective G hN⟩)
  by_cases h2 : N = 2
  · subst N; exact Or.inl ⟨rfl,⟨exceptionalCoordinates G⟩⟩
  by_cases hn : N%2=0
  · exact Or.inr (Or.inl ⟨by omega,hn,⟨higherEquiv G (by omega) hn⟩⟩)
  exact Or.inr (Or.inr ⟨Or.inr (by omega),odd_surjective G (by omega) (by omega)⟩)

end ChromaticSlice

end
end CommutingLifts
