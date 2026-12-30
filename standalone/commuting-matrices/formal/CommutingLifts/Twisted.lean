module
public import CommutingLifts.Product
public import CommutingLifts.Solve
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Fintype.EquivFin

/-!
# Lifting triples of squares
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

open Matrix
variable {K R I : Type*} [Field K] [CommRing R] {f : R →+* K}

variable [Fintype I] [CharP K 2]

/-- After applying Frobenius, the commuting lift is obtained by squaring
any lifts entry by entry and adding twice three correction matrices. -/
theorem Thickening.lift_square (hf : Thickening f) {A : Triple I K} (h : IsCommuting A) :
    HasLift f (sqTriple A) := by
  let orderI := LinearOrder.lift' _ (Fintype.equivFin I).injective
  obtain ⟨Y,hY⟩ := solve_obstruction h
  obtain ⟨U,rfl⟩ := hf.triple_onto A
  obtain ⟨V,rfl⟩ := hf.triple_onto Y
  refine ⟨(adjust U.1 V.1,adjust U.2.1 V.2.1,adjust U.2.2 V.2.2),?_,?_⟩
  · simp only [project,sqTriple,map_adjust]
  · exact ⟨hf.adjust_commute h.1 (congrArg Prod.fst hY),
           hf.adjust_commute h.2.1 (congrArg (fun u => u.2.1) hY),
           hf.adjust_commute h.2.2 (congrArg (fun u => u.2.2) hY)⟩

def AllSquares (A : Triple I K) : Prop :=
  (∀ i j, IsSquare (A.1 i j)) ∧ (∀ i j, IsSquare (A.2.1 i j)) ∧ (∀ i j, IsSquare (A.2.2 i j))

lemma Thickening.lift_of_squares (hf : Thickening f) {A : Triple I K}
    (h : IsCommuting A) (hs : AllSquares A) : HasLift f A := by
  obtain ⟨B,hB⟩ := exists_sq_entries hs.1
  obtain ⟨C,hC⟩ := exists_sq_entries hs.2.1
  obtain ⟨D,hD⟩ := exists_sq_entries hs.2.2
  have ha : sqTriple (B,C,D) = A := by simp [sqTriple,hB,hC,hD]
  rw [← ha] at h ⊢
  exact hf.lift_square ((square_commuting _).mp h)

end
end CommutingLifts
