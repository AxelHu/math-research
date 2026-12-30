module
public import CommutingLifts.FusionCharactersHorizontal

/-!
# Switching an arbitrary strip across a pair preserves the exact ballot bound
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace FusionCharacters

open Finset
open scoped Classical

def excess (x y z : Row) (j : ℕ) :=
  mass y z (j+1) - mass x y j

def Ballot (x y z : Row) : Prop := ∀ j, excess x y z j ≤ 0

/-- Move the third strip in front of the first two. -/
def moved (x y z w : Row) : Row :=
  excess (toggle x y (toggle y z w)) (toggle y z w) w

variable (x y z w : Row)

theorem excess_diff (j : ℕ) :
    excess x y z (j+1) - excess x y z j = z (j+1) - y (j+1) - (y j - x j) := by
  unfold excess
  rw [mass_succ y z (j+1), mass_succ x y j]
  omega

theorem moved_eq (j : ℕ) :
    moved x y z w j = excess x y z j - overlap y w j +
      before (overlap x (toggle y z w)) j := by
  unfold moved excess
  rw [mass_second, mass_second]
  simp only [before]
  omega

theorem moved_top :
    moved x y z w 0 = excess x y z 0 - overlap y w 0 := by
  rw [moved_eq]
  simp [before]

theorem moved_succ (j : ℕ) :
    moved x y z w (j+1) =
      max (excess x y z (j+1) - overlap y w (j+1))
        (min (excess x y z (j+1) + y (j+1) + (w (j+1) - z (j+1)) - x j)
             (excess x y z j)) := by
  rw [moved_eq]
  have h := excess_diff x y z j
  simp only [before, overlap, toggle]
  omega

/-- Every original excess is attained or exceeded at that row or the next. -/
theorem recover_excess (j : ℕ) :
    excess x y z j ≤ moved x y z w j ∨ excess x y z j ≤ moved x y z w (j+1) := by
  by_cases h : w (j+1) ≤ y j
  · left
    rw [moved_eq]
    have ht : overlap y w j = 0 := max_eq_right (by omega)
    have hu : 0 ≤ before (overlap x (toggle y z w)) j := by
      cases j with
      | zero => exact le_rfl
      | succ j => exact le_max_right _ _
    omega
  · right
    rw [moved_succ]
    have he := excess_diff x y z j
    omega

theorem excess_le_iff (d : ℤ) :
    (∀ j, moved x y z w j ≤ d) ↔ ∀ j, excess x y z j ≤ d := by
  constructor
  · intro h j
    rcases recover_excess x y z w j with l | l
    · exact l.trans (h j)
    · exact l.trans (h (j+1))
  · intro h j
    cases j with
    | zero =>
      rw [moved_top]
      have h₀ := h 0
      have ht : 0 ≤ overlap y w 0 := le_max_right _ _
      omega
    | succ j =>
      rw [moved_succ]
      have h₁ := h j
      have h₂ := h (j+1)
      have ht : 0 ≤ overlap y w (j+1) := le_max_right _ _
      omega

theorem ballot_move :
    Ballot (toggle x y (toggle y z w)) (toggle y z w) w ↔ Ballot x y z :=
  excess_le_iff x y z w 0

end FusionCharacters

end
end CommutingLifts
