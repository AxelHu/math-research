module
public import CommutingLifts.MatroidTestsTriple

/-!
# Choosing a prescribed middle vertex in a fixed component order
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace MatroidTests

open Finset Module Cumulants
open scoped Classical

open Restrictions

namespace Rooks

variable {s : ℕ} (o : OrderCode s)

def clockwise (a b c : Clr s) : Prop :=
  (o a < o b ∧ o b < o c) ∨ (o b < o c ∧ o c < o a) ∨ (o c < o a ∧ o a < o b)

theorem orientation {a b c : Clr s} (ha : a ≠ b) (hb : b ≠ c) (hc : a ≠ c) :
    clockwise o a b c ∨ clockwise o c b a := by
  have := o.injective.ne ha
  have := o.injective.ne hb
  have := o.injective.ne hc
  unfold clockwise
  omega

theorem realize (a b c : Clr s) (h : clockwise o a b c) :
    ∃ R : Rooks s (Fin 3), Function.Injective R.tag ∧ R.InOrder o ∧
      R.tag 0 = a ∧ R.tag 1 = b ∧ R.tag 2 = c := by
  unfold clockwise at h
  have ha : a ≠ b := fun e => (show o a ≠ o b by omega) (congrArg o e)
  have hb : b ≠ c := fun e => (show o b ≠ o c by omega) (congrArg o e)
  have hc : a ≠ c := fun e => (show o a ≠ o c by omega) (congrArg o e)
  have hi : Function.Injective (![a,b,c] : Fin 3 → Clr s) := by
    intro i j ht
    fin_cases i <;> fin_cases j <;> simp_all [Ne.symm ha, Ne.symm hb, Ne.symm hc]
  let make (v : Fin 3 → Fin 2) : Rooks s (Fin 3) :=
    ⟨![a,b,c], fun _ => 0, v, fun _ _ he _ => hi he⟩
  rcases h with h|h|h
  · refine ⟨make ![0,0,0],hi,⟨rfl,rfl,?_,?_,?_⟩,rfl,rfl,rfl⟩
    exacts [.inl ⟨h.1,rfl⟩, .inl ⟨h.1.trans h.2,rfl⟩, .inl ⟨h.2,rfl⟩]
  · refine ⟨make ![0,1,1],hi,⟨rfl,rfl,?_,?_,?_⟩,rfl,rfl,rfl⟩
    exacts [.inr ⟨h.1.trans h.2, show (0 : Fin 2) < 1 by decide⟩, .inr ⟨h.2,show (0 : Fin 2) < 1 by decide⟩, .inl ⟨h.1,rfl⟩]
  · refine ⟨make ![0,0,1],hi,⟨rfl,rfl,?_,?_,?_⟩,rfl,rfl,rfl⟩
    exacts [.inl ⟨h.2,rfl⟩, .inr ⟨h.1,show (0 : Fin 2) < 1 by decide⟩, .inr ⟨h.1.trans h.2, show (0 : Fin 2) < 1 by decide⟩]

end Rooks

end MatroidTests

end
end CommutingLifts
