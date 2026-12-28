module
public import CommutingLifts.CumulantsInputs

/-!
# Proving the componentwise sum for every subfamily
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants

namespace Input
open Finset Restrictions ColorTable
open scoped Classical
variable {s H n : ℕ}

theorem count_slots (m w : ℕ) (h : m ≤ w) : (∑ x : Fin w, if x.val < m then 1 else 0) = m := by
  rcases lt_or_eq_of_le h with he|rfl
  · rw [← card_filter]
    have e : univ.filter (fun x : Fin w => x.val < m) = Iio (⟨m,he⟩ : Fin w) := by
      ext x
      simp [Fin.lt_def]
    rw [e,Fin.card_Iio]
  · simp

namespace Rows
variable (A : Rows s H)

def partialRow (p : Clr s → Prop) (i : Fin H) :=
  ∑ c : Clr s, if p c then A.len c i else 0

theorem componentwise (p : Clr s → Prop) (i : Fin H) :
    (∑ t : A.Column, if p (A.color t) then (if i.val < A.height t then 1 else 0) else 0)
      = A.partialRow p i := by
  let f := fun t : A.Raw =>
    if p t.1 then (if t.2.val < A.len t.1 i then 1 else 0) else 0
  have he : (∑ t : A.Raw, f t) = A.partialRow p i := by
    rw [Fintype.sum_sigma,partialRow]
    refine sum_congr rfl fun c _ => ?_
    by_cases hp : p c
    · simp only [f,ite_eq_left hp]
      exact count_slots _ _ (le_sup (f := A.len c) (mem_univ i))
    · simp [f,hp]
  refine Eq.trans ?_ he
  refine Fintype.sum_equiv (show A.Column ≃ A.Raw from Equiv.refl _) _ _ fun t => ?_
  change _ = if p (A.color t) then (if A.slot t < A.len (A.color t) i then 1 else 0) else 0
  simp only [A.rows_iff]

end Rows
end Input

end Cumulants

end
end CommutingLifts
