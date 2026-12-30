module
public import CommutingLifts.Direction

/-!
# Conjugation and displacement
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

open Matrix
variable {K I : Type*} [CommRing K] [Fintype I] [LinearOrder I]

namespace Multiplier

open Tensor
variable [CharP K 2]

variable (G H : (Matrix I I K)ˣ) (A B X : Matrix I I K)

omit [CharP K 2] in
lemma act_one : act 1 X = X := by simp [act]

omit [CharP K 2] in
lemma act_prod : act (G*H) X = act H (act G X) := by
  simp only [act,mul_inv_rev,Units.val_mul,mul_assoc]

omit [CharP K 2] in
lemma act_add : act G (A+B) = act G A + act G B := by
  simp only [act,mul_add,add_mul]

omit [CharP K 2] in
lemma act_mul : act G (A*B) = act G A * act G B := by
  simp only [act,mul_assoc,Units.mul_inv_cancel_left]

omit [CharP K 2] in
lemma act_fixed {T : Matrix I I K} (h : Commute T G.val) : act G T = T := by
  rw [act,mul_assoc,h.eq,Units.inv_mul_cancel_left]

omit [CharP K 2] in
lemma act_T {T : Matrix I I K} (h : Commute T G.val) :
    act G (T*X) = T * act G X := by
  rw [act_mul,act_fixed G h]

omit [CharP K 2] in
lemma act_bracket {T : Matrix I I K} (h : Commute T G.val) :
    act G (bracket T X) = bracket T (act G X) := by
  rw [bracket,act_add,act_mul,act_mul,act_fixed G h]
  rfl

theorem e_act : e (act G X) = e X := by
  rw [act,e_cycle,Units.mul_inv_cancel_left]

def move (G : (Matrix I I K)ˣ) (X : Matrix I I K) := act G X + X

theorem move_prod : move (G*H) X = act H (move G X) + move H X := by
  rw [move,move,move,act_prod,act_add,add_assoc,← add_assoc (act H X),matrix_twice,zero_add]

lemma move_one : move 1 X = 0 := by rw [move,act_one,matrix_twice]

end Multiplier

end
end CommutingLifts
