module
public import CommutingLifts.Corner

/-!
# Mixed coefficients of the weighted triangle
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Jets

open Matrix Tensor
variable {I R : Type*} [CommRing R] [CharP R 2] [Fintype I]

omit [CharP R 2] in
lemma br_exp (A B : Matrix I I R) : bracket A B = A*B+B*A := rfl

omit [CharP R 2] in
lemma rev (A B : Matrix I I R) : bracket A B = bracket B A := add_comm _ _

omit [CharP R 2] in
lemma pull_trace (A B X : Matrix I I R) :
    trace (bracket A X * B) = trace (X * bracket A B) := by
  rw [rev A X,swap_trace]

omit [CharP R 2] in
private lemma pass (A : Matrix I I R) {B : Matrix I I R} (hb : Commute A B)
    (X : Matrix I I R) : bracket A (X*B) = bracket A X * B := by
  simp only [bracket,add_mul,mul_assoc,hb.eq]

omit [CharP R 2] in
private lemma carry_left (A : Matrix I I R) {B : Matrix I I R} (hb : Commute A B)
    (X : Matrix I I R) : bracket A (B*X) = B*bracket A X := by
  simp only [bracket,mul_add,← mul_assoc,hb.eq]

omit [CharP R 2] in
private lemma change {A B : Matrix I I R} (hab : Commute A B)
    (Z : Matrix I I R) : bracket A (bracket B Z) = bracket B (bracket Z A) := by
  rw [rev Z A]
  exact flow_flip hab Z

private lemma expand {A B C : Matrix I I R} (ab : Commute A B) (bc : Commute B C)
    (ca : Commute C A) (S : Matrix I I R) :
    A * bracket B S * C =
      S*(A*B*C) + A*B*C*S + bracket A (S*B*C) + bracket C (A*B*S) := by
  have h₁ : S*B*C*A = S*(A*B*C) := by
    rw [mul_assoc S B C,mul_assoc S (B*C),← (ab.mul_right ca.symm).eq,mul_assoc A B C]
  have h₂ : C*(A*B*S) = A*B*C*S := by
    rw [← mul_assoc C (A*B),(ca.mul_right bc.symm).eq]
  rw [br_exp A,br_exp C,h₁,h₂]
  simp only [bracket,mul_add,add_mul,← mul_assoc]
  have ht (D E F G : Matrix I I R) :
      D+E = F+G+(E+F)+(G+D) := by
    rw [show F+G+(E+F)+(G+D) = D+E+(F+F)+(G+G) by abel,matrix_twice,matrix_twice,
      add_zero,add_zero]
  exact ht _ _ _ _

/-- The mixed terms of the weighted identity, separated from the
quadratic terms in the three errors. -/
lemma mixed_weight {A B C : Matrix I I R} (ab : Commute A B)
    (bc : Commute B C) (ca : Commute C A) (Y Z : Matrix I I R) :
    trace (flow C A Y * A * bracket B Z) =
      trace (A*B*C*Y * bracket Z A) + trace (A*B*C*Z * bracket A Y) +
      trace (bracket A Y * C * A * bracket B Z) +
      trace (bracket Z A * B * C * bracket A Y) +
      trace (bracket C Y * A * B * bracket Z A) := by
  let P := A*B*C
  let S := bracket Z A
  have hp : Commute A P := ((Commute.refl A).mul_right ab).mul_right ca.symm
  have he : trace (bracket A Y * A * bracket B Z * C) =
      trace (P*Y*S) + trace (P*Z*bracket A Y) +
      trace (S*B*C*bracket A Y) + trace (bracket C Y*A*B*S) := by
    rw [mul_assoc (bracket C Y) A B,mul_assoc (bracket C Y) _ S,pull_trace C _ Y,
      trace_mul_comm (P*Z),pull_trace A (P*Z),trace_mul_comm (S*B*C),pull_trace A (S*B*C),
      carry_left _ hp,rev A Z,trace_mul_comm (P*Y) S,← mul_assoc S P Y,trace_mul_comm (S*P)]
    rw [mul_assoc (bracket A Y) A (bracket B Z),mul_assoc (bracket A Y),pull_trace A _ Y,
      pass A ca.symm,carry_left A (Commute.refl A),change ab,expand ab bc ca]
    simp only [P,S,Matrix.mul_add,trace_add,Matrix.mul_assoc]
  rw [flow,br_exp C (bracket A Y),Matrix.add_mul,Matrix.add_mul,trace_add]
  have h : trace (C * bracket A Y * A * bracket B Z) = trace (bracket A Y*A*bracket B Z*C) := by
    rw [trace_mul_comm _ C]
    simp only [mul_assoc]
  rw [h,he]
  change _ + _ = trace (P*Y*S) + trace (P*Z*bracket A Y) + _ + trace (S*B*C*bracket A Y) +
    trace (bracket C Y*A*B*S)
  abel

/-- One diagonal and one mixed contribution. The three copies combine
to a cross term in the full errors. -/
lemma at_vertex {A B C : Matrix I I R} (ab : Commute A B)
    (bc : Commute B C) (ca : Commute C A) (Y Z : Matrix I I R) :
    trace (C*bracket A Y*A*bracket C Y) +
      trace (flow C A Y * A * (bracket C Y + bracket B Z)) =
      trace (A*B*C*Y * bracket Z A) + trace (A*B*C*Z * bracket A Y) +
      trace (bracket A Y * C * A * (bracket C Y + bracket B Z)) +
      trace (bracket Z A * B * C * bracket A Y) +
      trace (bracket C Y * A * B * bracket Z A) := by
  rw [mul_add,trace_add,mixed_weight ab bc ca,mul_add,trace_add]
  have h : trace (flow C A Y*A*bracket C Y) = trace (C*bracket A Y*A*bracket C Y) +
      trace (bracket A Y*C*A*bracket C Y) := by
    rw [flow,br_exp C (bracket A Y),add_mul,add_mul,trace_add]
  rw [h]
  have hd (a b c d e f : R) :
      a + (a+b+(c+d+e+f)) = c + (b+d) + e + f := by
    rw [← add_assoc,← add_assoc a a b,CharTwo.add_self_eq_zero,zero_add]
    abel
  exact hd _ _ (_ + _) _ _ _

def incidence (A B X Y : Matrix I I R) := bracket B X + bracket A Y

lemma incidence_eq (A B X Y : Matrix I I R) :
    incidence A B X Y = cross A B X Y := by
  rw [incidence,cross,plus_comm,plus_comm,rev B X,add_comm]
  rfl

def localTrace (A B C Y Z : Matrix I I R) :=
  trace (C*bracket A Y*A*bracket C Y) +
    trace (flow C A Y * A * incidence B C Y Z)

def hidden (A B C X Y Z : Matrix I I R) :=
  trace (incidence A B X Y * C * A * incidence B C Y Z)

set_option maxHeartbeats 800000 in
theorem collect {A B C : Matrix I I R} (ab : Commute A B)
    (bc : Commute B C) (ca : Commute C A) (X Y Z : Matrix I I R) :
    localTrace A B C Y Z + localTrace B C A Z X + localTrace C A B X Y =
      pair (left (A*B*C) (X,Y,Z)) (deriv (A,B,C) (X,Y,Z)) +
      (hidden A B C X Y Z + hidden B C A Y Z X + hidden C A B Z X Y) := by
  have hx : B*C*A = A*B*C := by rw [← (ab.mul_right ca.symm).eq,← mul_assoc]
  have hy : C*A*B = A*B*C := by rw [ca.eq,mul_assoc A C B,← bc.eq,← mul_assoc]
  simp only [localTrace,incidence,at_vertex ab bc ca,at_vertex bc ca ab,at_vertex ca ab bc]
  simp only [hx,hy,rev Z A,rev X B,rev Y C,pair,left,deriv,← incidence_eq,hidden,incidence,
    Matrix.mul_add,Matrix.add_mul,trace_add]
  abel

end Jets

end
end CommutingLifts
