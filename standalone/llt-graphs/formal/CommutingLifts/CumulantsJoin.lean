module
public import CommutingLifts.CumulantsSubcolumns

/-!
# Reuniting the column sublists and adding the two statistics
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants

namespace Ribbon
open Finset ColorTable Restrictions Stock
open scoped Classical
variable {T L : Type*} {h : T → ℕ} [LinearOrder L]

open Blocks Alternant Polynomial
variable [LinearOrder T] {p : T → Prop} {n s : ℕ}

variable [Fintype T] (c : T → Clr s) (π : Part s)
attribute [local instance] ChainWeight.partType

def kept (j : Quotient π) (t : T) := block c π t = j

abbrev sublist (h : T → ℕ) (j : Quotient π) := lengths h (kept c π j)

def merge (h : T → ℕ) :
    ((j : Quotient π) × Box (sublist c π h j)) ≃ Box h where
  toFun z := includeBox z.2
  invFun x := ⟨block c π x.1,⟨x.1,rfl⟩,x.2⟩
  left_inv := by
    rintro ⟨j,⟨⟨t,ht⟩,i⟩⟩
    change block c π t = j at ht
    subst j
    rfl
  right_inv _ := rfl

def part (w : Box h → L) (j : Quotient π) : Box (sublist c π h j) → L :=
  w ∘ includeBox

theorem inv_sum (w : Box h → L) :
    ∑ j, inv (part c π w j) = score c π w (desc w) := by
  refine Eq.trans ?_ (Blocks.partition c π (fun z =>
    Fintype.card (Invs w z) - (desc w).arm z))
  refine sum_congr rfl fun j _ => ?_
  refine Eq.trans (sub_inv_sum w (kept c π j)) ?_
  exact sum_congr (univ_eq _ _) (fun _ _ => rfl)

omit [LinearOrder T] in
theorem major_sum (w : Box h → L) :
    ∑ j, major (desc (part c π w j)) = major (desc w) := by
  unfold major
  rw [← Fintype.sum_fiberwise (block c π) (fun t =>
    ∑ i : Fin (h t), if (desc w).up t i.val then h t - (i.val + 1) else 0)]
  refine sum_congr rfl fun j _ => ?_
  refine sum_congr (univ_eq _ _) fun t _ => ?_
  rfl

end Ribbon

end Cumulants

end
end CommutingLifts
