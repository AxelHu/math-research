module
public import CommutingLifts.CumulantsArm

/-!
# Labeled descent coefficients in the ordinary HHL filling sum
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants

namespace Ribbon
open Finset ColorTable Restrictions Stock
open scoped Classical
variable {T L : Type*} {h : T → ℕ} [LinearOrder L]

open Polynomial
attribute [local instance] ChainWeight.partType
variable [LinearOrder T] [Fintype T] [Fintype L] {s : ℕ}

/-- Each descent contributes leg + 1. The bottom cell has index 0,
so a step starting at j ends in row j+2 in the one-based convention. -/
def major (m : Mask h) : ℕ :=
  ∑ t, ∑ j : Fin (h t), if m.up t j.val then h t - (j.val+1) else 0

/-- Unadjusted inversions and the arm subtraction, within color blocks. -/
def score (c : T → Clr s) (π : Part s) (w : Box h → L) (m : Mask h) : ℕ :=
  ∑ t : Pairs T, if π (c t.val.1) (c t.val.2)
    then Fintype.card (Invs w t) - m.arm t else 0

omit [Fintype L] in
theorem subtraction (c : T → Clr s) (π : Part s) (w : Box h → L) :
    score c π w (desc w) +
      (∑ t : Pairs T, if π (c t.val.1) (c t.val.2) then (desc w).arm t else 0) =
    ∑ t : Pairs T, if π (c t.val.1) (c t.val.2) then Fintype.card (Invs w t) else 0 := by
  rw [score,← sum_add_distrib]
  refine sum_congr rfl fun t _ => ?_
  split
  · exact Nat.sub_add_cancel ((desc w).lower w rfl t)
  · rfl

abbrev Fiber (u : Box h → L) (m : Mask h) :=
  {x : (inventory u).Word // desc ((inventory u).read x) = m}

def refined (c : T → Clr s) (u : Box h → L) (m : Mask h) : ℤ[X] :=
  ∑ π : Part s, Series.mu π •
    ∑ x : Fiber u m, (X : ℤ[X]) ^ score c π ((inventory u).read x.val) m

def tableaux (u : Box h → L) (m : Mask h) :
    m.skew.grid.Tableau (inventory (V := m.skew.Cell) u) ≃ Fiber u m where
  toFun x := ⟨x.val,(m.valid _).mp x.property⟩
  invFun x := ⟨x.val,(m.valid _).mpr x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem refine_eq (c : T → Clr s) (u : Box h → L) (m : Mask h) :
    (m.setup c).alternating u = refined c u m := by
  unfold Grid.Setting.alternating refined
  refine sum_congr rfl fun π _ => congrArg (Series.mu π • ·) ?_
  refine Fintype.sum_equiv (tableaux u m) _ _ fun x => ?_
  refine congrArg ((X : ℤ[X]) ^ ·) (sum_congr rfl fun t _ => ?_)
  let w := (inventory u).read (tableaux u m x).val
  change (if π (c t.val.1) (c t.val.2) then m.skew.grid.attacks w t - m.arm t else 0) =
    (if π (c t.val.1) (c t.val.2) then Fintype.card (Invs w t) - m.arm t else 0)
  rw [m.attacks]

theorem individual (K : Type*) [Field K] [CharZero K] (c : T → Clr s) (m : Mask h) :
    ∃ N : ℕ, (∀ d, N < d → Subsingleton ((m.setup c).RSpace d K)) ∧
      ∀ u : Box h → L, (X-1)^s * (m.setup c).frobPoly K N u = refined c u m := by
  obtain ⟨N,hn⟩ := (m.setup c).bounded K
  exact ⟨N,hn,fun u => ((m.setup c).polynomial_formula hn u).trans (refine_eq c u m)⟩

end Ribbon

end Cumulants

end
end CommutingLifts
