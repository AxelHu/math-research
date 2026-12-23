import CutOverlaps.PlaceSelectFieldRing

noncomputable section
open Set Filter
open scoped Classical
namespace CutOverlaps.PlaceSelect.FieldTools

open Places

theorem integral_adjoin {R : Type} [CommRing R] [IsDomain R] [Countable R] [CharZero R]
    (u : R →+* ℂ) (hu : Function.Injective u) (base : Narrow (Set.range u))
    (S : Set ℂ) (fin : S.Finite) (h : ∀ x ∈ S, u.IsIntegralElem x) :
    Narrow (↑(Subring.closure S) : Set ℂ) := by
  letI := u.toAlgebra
  let B := Algebra.adjoin R S
  haveI : Module.Finite R B := Algebra.finite_adjoin_of_finite_of_isIntegral fin h
  letI : Module.IsTorsionFree R B := Module.isTorsionFree_iff_algebraMap_injective.mpr
    (fun _ _ e => hu (congrArg Subtype.val e))
  let j : B →+* ℂ := B.val.toRingHom
  have eq : j.comp (algebraMap R B) = u := RingHom.ext (fun _ => rfl)
  have n := module_finite (R:=R) j Subtype.val_injective (by rw [eq]; exact base)
  have sub : Subring.closure S ≤ B.toSubring := Subring.closure_le.mpr Algebra.subset_adjoin
  exact below n (fun x hx => ⟨⟨x,sub hx⟩,rfl⟩)

end CutOverlaps.PlaceSelect.FieldTools
