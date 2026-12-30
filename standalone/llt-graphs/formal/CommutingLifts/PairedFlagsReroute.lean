module
public import Mathlib.Algebra.BigOperators.Ring.List
public import Mathlib.Tactic.Ring

/-!
# Ordered-match weights under postponement of the first opening
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace PairedFlags

open scoped Classical

namespace Matching

abbrev Choice := Bool × Bool

variable {K : Type*} [CommRing K] (q : K)

/-- Height is the current excess of selected left over selected right indices.
The empty suffix enforces the equality of the two total sizes. -/
def weight : ℕ → List Choice → K
  | h, [] => if h = 0 then 1 else 0
  | h, (true, false) :: t => weight (h+1) t
  | h, (false, true) :: t => (1-q^h) * weight (h-1) t
  | h, _ :: t => weight h t

/-- Each previously unselected left position can absorb the opening.
The first component counts the earlier unselected left positions. -/
def reroutings : List Choice → List (ℕ × List Choice)
  | [] => []
  | (true,b) :: t =>
      (reroutings t).map fun (n,w) => (n,(true,b) :: w)
  | (false,b) :: t =>
      (0,(true,b) :: t) ::
      (reroutings t).map fun (n,w) => (n+1,(false,b) :: w)

def delayed (h : ℕ) (xs : List (ℕ × List Choice)) : K :=
  (xs.map fun (n,w) => q^n * weight q h w).sum

theorem telescopes (w : List Choice) (h : ℕ) :
    weight q (h+1) w = (1-q) * delayed q h (reroutings w) := by
  induction w generalizing h with
  | nil => simp [weight, delayed, reroutings]
  | cons e t ih =>
    obtain ⟨a,b⟩ := e
    cases a <;> cases b
    · simp only [weight, reroutings, delayed, List.map_cons, List.sum_cons, pow_zero,
          one_mul, List.map_map, Function.comp_def, pow_succ', mul_assoc]
      rw [List.sum_map_mul_left]
      change weight q (h+1) t =
        (1-q) * (weight q (h+1) t + q * delayed q h (reroutings t))
      rw [ih h]
      ring
    · simp only [weight, reroutings, delayed, List.map_cons, List.sum_cons, pow_zero,
          one_mul, List.map_map, Function.comp_def, pow_succ']
      cases h with
      | zero => simp [pow_zero]
      | succ h =>
        simp only [Nat.succ_sub_one]
        simp_rw [show ∀ x y : K, q*x*((1-q^(h+1))*y) = (q*(1-q^(h+1)))*(x*y)
          from fun _ _ => by ring]
        rw [List.sum_map_mul_left]
        change (1-q*q^(h+1)) * weight q (h+1) t =
          (1-q) * (weight q (h+1) t + q*(1-q^(h+1)) * delayed q h (reroutings t))
        rw [ih h]
        ring
    · exact ih (h+1) |>.trans (by simp [delayed, reroutings, Function.comp_def, weight])
    · exact ih h |>.trans (by simp [delayed, reroutings, Function.comp_def, weight])

end Matching

end PairedFlags

end
end CommutingLifts
