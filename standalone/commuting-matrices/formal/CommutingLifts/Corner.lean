module
public import CommutingLifts.TraceRemainder

/-!
# An edge calculation with two separate endpoint terms
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Jets

open Matrix Tensor Multiplier
variable {I R : Type*} [CommRing R] [CharP R 2] [Fintype I] [LinearOrder I]

def corner (B X : Matrix I I R) := g B X + q (bracket B X) (B*X)

omit [LinearOrder I] [CharP R 2] in
lemma swap_trace (X Y Z : Matrix I I R) :
    trace (bracket X Y * Z) = trace (X * bracket Y Z) := by
  simp only [bracket,add_mul,mul_add,trace_add]
  rw [mul_assoc Y X Z,trace_mul_comm Y]
  simp only [mul_assoc]

omit [LinearOrder I] in
lemma commute_dist (B C X : Matrix I I R) :
    B*C*X + X*(B*C) = B * bracket C X + bracket B X * C := by
  simp only [bracket,mul_add,add_mul,← mul_assoc]
  rw [add_assoc,← add_assoc (B*X*C),matrix_twice,zero_add]

omit [LinearOrder I] [CharP R 2] in
private lemma move_turn {B C : Matrix I I R} (h : Commute B C)
    (X S : Matrix I I R) :
    trace (bracket B S * (B*C*X)) = trace (S*(B*C)*bracket B X) := by
  rw [show bracket B S = bracket S B from add_comm _ _,swap_trace]
  have hx : bracket B (B*C*X) = B*C*bracket B X := by
    simp only [bracket,mul_add,← mul_assoc]
    rw [mul_assoc B B C,h.eq,← mul_assoc B C B,h.eq]
  rw [hx,← mul_assoc S]

/-- A form of the edge identity that separates the two endpoints. -/
theorem edge_split {B C : Matrix I I R} (h : Commute B C) (X : Matrix I I R) :
    trace (defect B C * sqEntries X) =
      corner B (bracket C X) + corner C (bracket B X) +
      trace (B * bracket C X * C * bracket B X) := by
  let S := bracket C X
  let P := bracket B X
  let H := bracket B S
  have hc : H = bracket C P := flow_flip h X
  have hr : q (B*C*X) H + q H (X*(B*C)) =
      trace (S*(B*C)*P) + q H (B*S+P*C) := by
    rw [show B*S + P*C = B*C*X + X*(B*C) from (commute_dist B C X).symm,
      q_add_right,← move_turn h X S]
    change _ = trace (H * (B*C*X)) + (q H (B*C*X) + _)
    have hh : trace H = 0 := trace_bracket B S
    have hx := q_swap H (B*C*X)
    rw [hh,zero_mul,zero_add] at hx
    rw [← hx]
    ring_nf
    simp [CharTwo.two_eq_zero]
  have he : e H = trace (H * (C*P)) := by
    have hm : commutator C P = H := by rw [plus_comm,hc]; rfl
    have hh := e_comm C P
    rwa [hm,trace_mul_comm] at hh
  have ht : e H = trace (B*S*C*P) + trace (S*(B*C)*P) := by
    rw [he]
    simp only [H,bracket,add_mul,trace_add,mul_assoc]
  have hq : q H (P*C) = q H (C*P) + e H := by
    change _ = _ + q H H
    have hk : C*P+H = P*C := by
      rw [hc,bracket,← add_assoc,matrix_twice,zero_add]
    rw [← q_add_right,hk]
  rw [edge h X]
  change g B S + g C P + (q (B*C*X) H + q H (X*(B*C))) =
    (g B S + q H (B*S)) + (g C P + q (bracket C P) (C*P)) + trace (B*S*C*P)
  rw [← hc,hr,q_add_right,hq,ht]
  ring_nf
  simp [CharTwo.two_eq_zero]

private lemma swap_turn (A C D : Matrix I I R) :
    q (bracket A D) (C * A) + q (C * A) (bracket A D) =
        trace (bracket A C * A * D) := by
  rw [q_swap,trace_bracket,zero_mul,zero_add]
  simp only [bracket,Matrix.add_mul,trace_add]
  rw [trace_mul_comm (A*D) (C*A),mul_assoc D A (C*A),trace_mul_comm D]
  simp only [← mul_assoc]
  exact add_comm _ _

lemma corner_polar (A C D : Matrix I I R) :
    corner A (C+D) = corner A C + corner A D +
      trace (bracket A C * A * D) + q (bracket A D) (bracket A C) := by
  rw [← swap_turn]
  simp only [corner,polar,bracket,Matrix.mul_add,Matrix.add_mul,q_add_left,q_add_right]
  ring_nf
  simp [CharTwo.two_eq_zero]

open WittCoordinates in
lemma corner_sum {J : Ideal R} (hj : J*J = ⊥) {Y Z : Matrix I I R}
    (hs : Within J (Y+Z)) (A : Matrix I I R) :
    corner A Y + corner A Z = trace (bracket A Y*A*(Y+Z)) +
      q (bracket A (Y+Z)) (bracket A Y) := by
  have hw : Within J (bracket A (Y+Z)) := (hs.left A).add (hs.right A)
  have hv : g A (Y+Z) = 0 := by simpa [d] using d_vanish hj hs A 0
  have hz : corner A (Y+Z) = 0 := by
    rw [corner,hv,q_vanish hj hw (hs.left _),zero_add]
  have hh := corner_polar A Y (Y+Z)
  rw [drop_double,hz,add_zero] at hh
  rw [hh,← add_assoc,← add_assoc,CharTwo.add_self_eq_zero,zero_add]

end Jets

end
end CommutingLifts
