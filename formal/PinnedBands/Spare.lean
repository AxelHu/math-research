import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith

/-! The backward enumeration in the conditional sparse-frequency count.
The gap transitions need not coincide and do not have to commute. -/

namespace PinnedBands

/-- At good endpoints, a bounded transition and separation give a
unique predecessor. The metric can be the sup norm on vector phases. -/
theorem unique_predecessor {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E →L[ℝ] E) {x y r s t : E} {b : ℝ}
    (sep : r ≠ s → 1 ≤ ‖r - s‖)
    (hx : ‖x - t‖ ≤ b) (hy : ‖y - t‖ ≤ b)
    (hr : ‖r - A x‖ ≤ b) (hs : ‖s - A y‖ ≤ b)
    (small : 2*b*(1+‖A‖) < 1) : r = s := by
  by_contra hne
  have h1 := dist_triangle x t y
  simp only [dist_eq_norm, norm_sub_rev t y] at h1
  have h2 := mul_le_mul_of_nonneg_left (show ‖x-y‖ ≤ 2*b by linarith) (norm_nonneg A)
  have h3 := A.le_opNorm (x-y)
  rw [map_sub] at h3
  have h4 := dist_triangle r (A x) s
  have h5 := dist_triangle (A x) (A y) s
  simp only [dist_eq_norm, norm_sub_rev (A y) s] at h4 h5
  linarith only [hr,hs,h2,h3,h4,h5,sep hne,small]

variable {I : Type*} [DecidableEq I]

def backward (B : ℕ → I → Finset I) : ℕ → Finset I → Finset I
  | 0, S => S
  | n+1, S => backward B n (S.biUnion (B n))

theorem path_mem (B : ℕ → I → Finset I) (x : ℕ → I)
    (n : ℕ) (S : Finset I) (hx : x n ∈ S)
    (hB : ∀ i < n, x i ∈ B i (x (i+1))) : x 0 ∈ backward B n S := by
  induction n generalizing S with
  | zero => exact hx
  | succ n ih =>
    exact ih (S.biUnion (B n))
      (Finset.mem_biUnion.mpr ⟨x (n+1),hx,hB n (Nat.lt_succ_self n)⟩)
      (fun i hi => hB i (Nat.lt_succ_of_lt hi))

/-- Cap each short good gap by one, and charge all remaining lengths
to the exceptional budget. -/
theorem count_initial (B : ℕ → I → Finset I) (cost : ℕ → ℕ)
    (base : ℕ) (caps : ∀ i y, (B i y).card ≤ base ^ cost i)
    (n : ℕ) (S : Finset I) :
    (backward B n S).card ≤ S.card * base ^ (∑ i ∈ Finset.range n, cost i) := by
  induction n generalizing S with
  | zero => simp [backward]
  | succ n ih =>
    have h : (S.biUnion (B n)).card ≤ S.card * base ^ cost n := calc
      _ ≤ ∑ y ∈ S, (B n y).card := Finset.card_biUnion_le
      _ ≤ ∑ _y ∈ S, base ^ cost n := Finset.sum_le_sum fun y _ => caps n y
      _ = _ := by simp
    rw [backward, Finset.sum_range_succ, pow_add, mul_comm (_ ^ _) _, ← mul_assoc]
    exact (ih _).trans (Nat.mul_le_mul_right _ h)

end PinnedBands
