module
public import CommutingLifts.FusionMinorsDetour

/-!
# Classifying every changed edge in the extreme-minor staircase
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace FusionMinors

open Finset
open scoped Classical

namespace Grid

/-- The added level in column j through letter a. Here 1 ≤ j ≤ a. -/
def height (i u a j : ℕ) : ℤ :=
  if i < j then 0
  else if j ≤ u then 2
  else if a+u+1 < 2*j then 0
  else if a+u+1 = 2*j then 1
  else 2

def one (i u a j : ℕ) : ℤ := if height i u a j = 1 then 1 else 0

/-- The row sum through column j for the added letter a. -/
def row (i u a j : ℕ) : ℤ :=
  if a ≤ u then (if a ≤ j then 2 else 0)
  else if a+u ≤ 2*i ∧ a+u ≤ 2*j then 1 else 0

variable (i u a j : ℕ)

theorem shift_b (hj : 0 < j) (hu : u < i) :
    max 0 (row i u (a+1) j - row i u a (j-1)) = one i u a j := by
  unfold one height row
  split_ifs <;> omega

theorem use_added {x y : ℤ} :
    max 0 (x+y) ≤ max 0 x + max 0 y := by
  omega

theorem shift_vertical :
    height i u (a+1) j - height i u a j =
      one i u (a+1) j + one i u a j := by
  unfold one height
  split_ifs <;> omega

theorem shift_diagonal (hj : j ≤ a) (hu : u < i)
    (hv : u = 0 ∨ a+u < 2*i) :
    height i u a j - height i u (a+1) (j+1) =
      one i u a j + one i u (a+1) (j+1) ∨
    (j = i ∧ u = 0 ∧ 2*i ≤ a ∧ height i u a j = 2 ∧
      height i u (a+1) (j+1) = 0) := by
  unfold one height
  split_ifs <;> omega

theorem shift_root :
    height i u a a = one i u a a ∨ a ≤ u ∧ height i u a a = 2 := by
  unfold one height
  split_ifs <;> omega

end Grid

end FusionMinors

end
end CommutingLifts
