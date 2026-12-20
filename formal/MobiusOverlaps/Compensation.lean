import MobiusOverlaps.Information

/-! Nonnegative terms for the truncated likelihood comparison.
Every marginal ratio integrates to at most one, even with zero
denominators. Only the U alphabet enters the tail cost. -/

noncomputable section
open Real
namespace MobiusOverlaps.Cuts.Table

variable {U V R : Type*} [Fintype U] [Fintype V] [Fintype R]
  (P Q : Table U V R)

def width (U : Type*) [Fintype U] := (Fintype.card U : ℝ)

theorem width_pos (U : Type*) [Fintype U] [Nonempty U] : 0 < width U := by
  unfold width
  exact_mod_cast Fintype.card_pos (α := U)

theorem width_one (U : Type*) [Fintype U] [Nonempty U] : 1 ≤ width U := by
  unfold width
  exact_mod_cast Fintype.card_pos (α := U)

def rowCost (x : Atom U V R) := P.mass x * (Q.row x.2.2 / P.row x.2.2)

def leftCost (x : Atom U V R) :=
  Q.mass x * (P.left x.1 x.2.2 / Q.left x.1 x.2.2)

def rightCost (x : Atom U V R) :=
  Q.mass x * (P.right x.2.1 x.2.2 / Q.right x.2.1 x.2.2)

def tailCost (x : Atom U V R) :=
  Q.mass x * (Q.row x.2.2 / width U / Q.left x.1 x.2.2)

theorem row_cost : ∑ x, P.rowCost Q x ≤ 1 := by
  unfold rowCost
  rw [P.sum_row (fun r => Q.row r / P.row r)]
  exact (Finset.sum_le_sum (fun _ _ => cancel_le (Q.row_nonneg _))).trans_eq Q.row_sum

theorem left_cost : ∑ x, P.leftCost Q x ≤ 1 := by
  unfold leftCost
  rw [Q.sum_left (fun u r => P.left u r / Q.left u r)]
  refine le_trans ?_ P.total_left.le
  exact Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => cancel_le (P.left_nonneg _ _)

theorem right_cost : ∑ x, P.rightCost Q x ≤ 1 := by
  unfold rightCost
  rw [Q.sum_right (fun v r => P.right v r / Q.right v r)]
  refine le_trans ?_ P.total_right.le
  exact Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => cancel_le (P.right_nonneg _ _)

theorem tail_cost [Nonempty U] : ∑ x, Q.tailCost x ≤ 1 := by
  unfold tailCost
  rw [Q.sum_left (fun u r => Q.row r / width U / Q.left u r)]
  refine le_trans (b := ∑ _u : U, ∑ r, Q.row r / width U) ?_ ?_
  · exact Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ =>
      cancel_le (div_nonneg (Q.row_nonneg _) (width_pos U).le)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,←Finset.sum_div,Q.row_sum]
  exact (mul_div_cancel₀ _ (width_pos U).ne').le

end MobiusOverlaps.Cuts.Table
