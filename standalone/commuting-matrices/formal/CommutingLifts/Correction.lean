module
public import CommutingLifts.Interchange

/-!
# The centralizer identity for arbitrary nilpotency length
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

open Matrix
variable {K I : Type*} [Field K] [Fintype I] [LinearOrder I]

namespace Multiplier

open Tensor
variable [CharP K 2]

/-- The transfer function on a matrix above the stabilizer of the
functional induced by X. The witness D solves [T,D] = X^G − X. -/
def w (T U X : Matrix I I K) (G : (Matrix I I K)ˣ) (Y D : Matrix I I K) :=
  r G Y X + q X (move G X) + eta T U D

lemma w_kernel (T U X Y : Matrix I I K) :
    w T U X 1 (sqEntries Y) 0 = (trace (Y * X))^2 := by
  rw [w,r_kernel,move_one,q_zero_right,eta_zero,add_zero,add_zero]

theorem r_move (G H : (Matrix I I K)ˣ) (Y V X : Matrix I I K) :
    r (G*H) (prod₂ G Y H V) X + q X (move (G*H) X) =
    (r G Y X + q X (move G X)) + (r H V X + q X (move H X)) +
    r H V (move G X) + q (move H X) (act H (move G X)) := by
  have hg : act G X = X + move G X := by
    rw [move,add_left_comm,matrix_twice,add_zero]
  rw [crossed,move_prod,hg,r_polar]
  have hh : move H X = act H X + X := rfl
  simp only [hh,q_add_left,q_add_right]
  ring

variable {G H : (Matrix I I K)ˣ} {T U X Y V D E F : Matrix I I K}

lemma composed_witness (h : Commute T H.val)
    (hd : bracket T D = move G X) (he : bracket T E = move H X) :
    bracket T (E + act H D) = move (G*H) X := by
  rw [move_prod,← hd,← he,act_bracket H D h,add_comm (bracket T (act H D))]
  rw [bracket,Matrix.mul_add,Matrix.add_mul,add_add_add_comm]
  rfl

/-- No assumption on T² is used for the general correction. The choice
of witness for the product GH is independent of the two initial choices. -/
theorem correction (hT : Chosen T U) (h : Central T U H V)
    (hd : bracket T D = move G X) (he : bracket T E = move H X)
    (hf : bracket T F = move (G*H) X) :
    w T U X (G*H) (prod₂ G Y H V) F =
      w T U X G Y D + w T U X H V E + trace (T * bracket T (act H D) * E) := by
  have eq := eta_eq hT (hf.trans (composed_witness h.first hd he).symm)
  unfold w
  rw [r_move,eq,eta_polar,← hd,← he,eta_change h,act_bracket H D h.first]
  ring_nf
  simp [CharTwo.two_eq_zero]

omit [LinearOrder I] [CharP K 2] in
/-- If T² vanishes, the residual is the trace of a product of two operators
with image in the image of T. -/
lemma small_residual (ht : T*T = 0) (D E : Matrix I I K) :
    trace (T * bracket T D * E) = trace ((T*D)*(T*E)) := by
  rw [bracket,mul_add,← mul_assoc,ht,zero_mul,zero_add]
  simp only [mul_assoc]

end Multiplier

end
end CommutingLifts
