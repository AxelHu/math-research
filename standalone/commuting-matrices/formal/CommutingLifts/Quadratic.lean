module
public import CommutingLifts.Edge

/-!
# The second coefficient on singletons and pairs
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

open Matrix
variable {K I : Type*} [Field K] [Fintype I] [LinearOrder I]

namespace Tensor

variable [CharP K 2]

omit [CharP K 2] in
lemma e_three (A B C : Matrix I I K) :
    e (A+B+C) + (e A + e B + e C) = e (A+B) + e (B+C) + e (C+A) := by
  simp only [e_add,q_add_left,q_add_right]
  ring

omit [LinearOrder I] in
lemma cross_eq {a b X Y : Matrix I I K} (h : bracket a Y = bracket b X) :
    X * b + Y * a = b * X + a * Y := by
  have hh : (X*b + Y*a) + (b*X+a*Y) = 0 := by
    calc
      _ = bracket a Y + bracket b X := by
        simp only [bracket,add_assoc,add_comm,add_left_comm]
      _ = 0 := by rw [h,matrix_twice]
  apply add_right_cancel (b := b*X+a*Y)
  rw [hh,matrix_twice]

lemma e_cross {a b c X Y : Matrix I I K} (h : bracket a Y = bracket b X)
    (hbc : Commute b c) (hac : Commute a c) :
    e (X * (b*c) + Y * (c*a)) = e (b*c*X + c*a*Y) := by
  calc
    _ = e ((X*b + Y*a) * c) := by rw [add_mul,mul_assoc,mul_assoc Y,hac.eq]
    _ = e (c * (b*X + a*Y)) := by rw [cross_eq h,e_cycle]
    _ = _ := by rw [mul_add,← mul_assoc,← mul_assoc,hbc.eq]

lemma e_triangle {a b c X Y Z : Matrix I I K}
    (hab : Commute a b) (hbc : Commute b c) (hca : Commute c a)
    (ha : bracket b Z = bracket c Y) (hb : bracket c X = bracket a Z)
    (hc : bracket a Y = bracket b X) :
    e (b*c*X + c*a*Y + a*b*Z) = e (X*(b*c) + Y*(c*a) + Z*(a*b)) := by
  apply add_right_cancel (b := e (b*c*X) + e (c*a*Y) + e (a*b*Z))
  rw [e_three,e_cycle (b*c) X,e_cycle (c*a) Y,e_cycle (a*b) Z,e_three]
  rw [e_cross hc hbc hca.symm,e_cross ha hca hab.symm,e_cross hb hab hbc.symm]

end Tensor

end
end CommutingLifts
