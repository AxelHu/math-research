module
public import CommutingLifts.Quadratic

/-!
# Conservation around one triangle
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

open Matrix
variable {K I : Type*} [Field K] [Fintype I] [LinearOrder I]

namespace Tensor

variable [CharP K 2]

omit [LinearOrder I] in
lemma distribute (B C X : Matrix I I K) :
    B*C*X + X*(B*C) = B * bracket C X + bracket B X * C := by
  simp only [bracket,mul_add,add_mul,mul_assoc]
  rw [add_assoc,← add_assoc (B * (X * C)),matrix_twice,zero_add]

variable {a b c X Y Z : Matrix I I K}

omit [LinearOrder I] [CharP K 2] in
lemma two_flows (hbc : Commute b c) (hc : bracket a Y = bracket b X) :
    flow c a Y = flow b c X := by
  unfold flow
  rw [hc]
  exact flow_flip hbc.symm X

omit [LinearOrder I] in
lemma sum_flows (ha : bracket b Z = bracket c Y) (hb : bracket c X = bracket a Z)
    (hc : bracket a Y = bracket b X) :
    b*c*X + c*a*Y + a*b*Z + (X*(b*c) + Y*(c*a) + Z*(a*b)) =
    flow b c X + flow c a Y + flow a b Z := by
  calc
    _ = (b*c*X + X*(b*c)) + (c*a*Y + Y*(c*a)) + (a*b*Z + Z*(a*b)) := by
      simp only [add_assoc,add_left_comm,add_comm]
    _ = _ := by
      rw [distribute,distribute,distribute,hc,ha,hb]
      unfold flow
      rw [hc,ha,hb]
      simp only [bracket,add_assoc,add_left_comm,add_comm]

omit [LinearOrder I] in
lemma total_flow (hbc : Commute b c)
    (ha : bracket b Z = bracket c Y) (hb : bracket c X = bracket a Z)
    (hc : bracket a Y = bracket b X) :
    b*c*X + c*a*Y + a*b*Z + (X*(b*c) + Y*(c*a) + Z*(a*b)) = flow a b Z := by
  rw [sum_flows ha hb hc,two_flows hbc hc,matrix_twice,zero_add]

end Tensor

end
end CommutingLifts
