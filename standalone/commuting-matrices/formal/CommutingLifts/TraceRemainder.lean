module
public import CommutingLifts.Contraction
public import CommutingLifts.Paths

/-!
# An exact weighted trace formula for nearly tangent vectors
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Jets

open Matrix Tensor Multiplier
variable {I R : Type*} [CommRing R] [CharP R 2] [Fintype I]

lemma plus_comm (A B : Matrix I I R) : commutator A B = A*B + B*A := by
  rw [commutator,sub_eq_add_neg,neg_eq_iff_add_eq_zero.mpr (matrix_twice _)]

omit [CharP R 2] in
lemma trace_comm (A B : Matrix I I R) : trace (commutator A B) = 0 := by
  rw [commutator,trace_sub,trace_mul_comm,sub_self]

section
variable [LinearOrder I]

lemma e_comm (A B : Matrix I I R) :
    e (commutator A B) = trace (A*B*commutator A B) := by
  have hs : trace (A*B) * trace (A*B) + trace (A*B*(A*B)) = 0 := by
    rw [← q_swap,CharTwo.add_self_eq_zero]
  have hu := eq_neg_of_add_eq_zero_left hs
  rw [neg_eq_iff_add_eq_zero.mpr (CharTwo.add_self_eq_zero _)] at hu
  rw [plus_comm,e_add,e_cycle B A,CharTwo.add_self_eq_zero,zero_add,q_swap,
    trace_mul_comm B A,hu,Matrix.mul_add,trace_add]

/-- The quadratic correction for the sum of two commutators. -/
lemma e_two (A B C D : Matrix I I R) :
    e (commutator A B + commutator C D) =
      trace ((A*B+C*D)*(commutator A B + commutator C D)) +
      trace (A*B*(C*D)) + trace (B*A*(D*C)) := by
  rw [e_add,e_comm,e_comm,q_swap,trace_comm,zero_mul,zero_add]
  simp only [plus_comm,Matrix.mul_add,Matrix.add_mul,trace_add]
  rw [trace_mul_comm (C*D) (A*B),trace_mul_comm (C*D) (B*A)]
  have h3 : (3 : R) = 1 := by
    rw [show (3 : R) = 2+1 by ring,CharTwo.two_eq_zero,zero_add]
  ring_nf
  simp [h3]

lemma e_corner {A B C : Matrix I I R} (ab : Commute A B)
    (bc : Commute B C) (ca : Commute C A) (X Y : Matrix I I R) :
    e (C * cross A B X Y) =
      trace ((A*C*Y+C*X*B)*(C * cross A B X Y)) +
      trace (A*B*C*(Y*C*X)) + trace (A*B*C*(X*C*Y)) := by
  have he : C * cross A B X Y = commutator A (C*Y) + commutator (C*X) B := by
    simp only [cross,plus_comm,Matrix.mul_add,← mul_assoc,ca.eq,bc.eq]
  rw [he,e_two,← mul_assoc A C Y]
  have h₁ : trace (A*C*Y*(C*X*B)) = trace (A*B*C*(Y*C*X)) := by
    rw [← mul_assoc (A*C*Y) (C*X) B,trace_mul_comm _ B]
    simp only [← mul_assoc]
    rw [← ab.eq]
  have h₂ : trace (C*Y*A*(B*(C*X))) = trace (A*B*C*(X*C*Y)) := by
    rw [mul_assoc (C*Y) A,trace_mul_comm (C*Y)]
    simp only [← mul_assoc]
  rw [h₁,h₂]

end

omit [Fintype I] in
lemma drop_double (X Y : Matrix I I R) : X+(X+Y) = Y := by
  rw [← add_assoc,matrix_twice,zero_add]

private lemma trace_rearrange (A B C X Y Z : Matrix I I R) :
    commutator C X * Y + commutator C Y * X + commutator (cross A B X Y) Z =
      X*cross B C Y Z + Y*cross C A Z X + Z*cross A B X Y +
      (commutator C (X*Y + Y*X) + commutator A (Y*Z) + commutator B (X*Z)) := by
  conv_lhs =>
    rw [← add_zero (_ + commutator _ Z), ← matrix_twice (X*Z*B + X*Y*C + Y*X*C + Y*Z*A)]
  simp only [cross,plus_comm,Matrix.mul_add,Matrix.add_mul,← mul_assoc]
  abel

private lemma change_weight {B C : Matrix I I R} (bc : Commute B C)
    (A X Y Z : Matrix I I R) :
    X*C*B*C+A*Z*B*C+A*C*Y*C+A*C*B*Z + (A*C*Y+C*X*B)*C =
      cross C A Z X*B*C + commutator Z (A*B*C) := by
  have ht : A*C*B = A*B*C := by rw [mul_assoc,← bc.eq,mul_assoc]
  simp only [cross,plus_comm,Matrix.add_mul,← mul_assoc,ht,
    add_comm,add_left_comm,add_assoc,matrix_twice,drop_double,add_zero]

private lemma trace_simplify {P A B C : Matrix I I R}
    (pa : Commute P A) (pb : Commute P B) (pc : Commute P C)
    (X Y Z : Matrix I I R) :
    trace (P*C*commutator X Y) + trace (P*(Y*C*X)) + trace (P*(X*C*Y)) +
    trace (commutator Z P * cross A B X Y) =
    trace (P*(X*cross B C Y Z + Y*cross C A Z X + Z*cross A B X Y)) := by
  have he : C*commutator X Y + Y*C*X + X*C*Y = commutator C X * Y + commutator C Y * X := by
    simp only [plus_comm,mul_add,add_mul,← mul_assoc]
    ac_rfl
  have kill (D U : Matrix I I R) (h : Commute P D) :
      trace (P*commutator D U) = 0 := by
    rw [turn_trace]
    simp [commutator,h.eq]
  have hh : trace (P*(commutator C (X*Y + Y*X) + commutator A (Y*Z) +
      commutator B (X*Z))) = 0 := by
    rw [Matrix.mul_add,Matrix.mul_add,trace_add,trace_add,kill _ _ pc,
      kill _ _ pa,kill _ _ pb,add_zero,add_zero]
  rw [mul_assoc P C,← trace_add,← trace_add,← mul_add,← mul_add,he,
    trace_mul_comm (commutator Z P),turn_trace,← trace_add,← mul_add,
    trace_rearrange,Matrix.mul_add P,trace_add,hh,add_zero]

/-- Second-order coefficient of the weighted commutator trace. -/
def secondTrace (A B C X Y Z : Matrix I I R) :=
  trace (A*B*C*C*commutator X Y) +
  trace ((X*C*B*C + A*Z*B*C + A*C*Y*C + A*C*B*Z) * cross A B X Y)

variable [LinearOrder I]

/-- The last error is explicitly quadratic in the linearized commutators. -/
theorem remainder {A B C : Matrix I I R} (ab : Commute A B)
    (bc : Commute B C) (ca : Commute C A) (X Y Z : Matrix I I R) :
    secondTrace A B C X Y Z + e (C * cross A B X Y) =
      pair (left (A*B*C) (X,Y,Z)) (deriv (A,B,C) (X,Y,Z)) +
      trace (cross C A Z X * B * C * cross A B X Y) := by
  have h := trace_simplify (((Commute.refl A).mul_left ab.symm).mul_left ca)
    ((ab.mul_left (Commute.refl B)).mul_left bc.symm)
    ((ca.symm.mul_left bc).mul_left (Commute.refl C)) X Y Z
  have hp (x y a b c : R) : x + y + (a + b + c) = x + b + c + (y + a) := by ac_rfl
  rw [secondTrace,e_corner ab bc ca,hp,← mul_assoc (A*C*Y+C*X*B) C,
    ← trace_add _ ((A*C*Y+C*X*B)*C*_),← add_mul,change_weight bc,add_mul,trace_add,add_comm (trace (cross C A Z X * B * C * _)),
    ← add_assoc,h,← contract_pair]
  rfl

/-- On a square-zero ideal only the weighted trace pairing survives. -/
theorem almost_tangent {J : Ideal R} (hj : J * J = ⊥) {A B C : Matrix I I R}
    (ab : Commute A B) (bc : Commute B C) (ca : Commute C A) (X Y Z : Matrix I I R)
    (he : WittCoordinates.Within J (cross A B X Y))
    (hg : WittCoordinates.Within J (cross C A Z X)) :
    secondTrace A B C X Y Z =
      pair (left (A*B*C) (X,Y,Z)) (deriv (A,B,C) (X,Y,Z)) := by
  have h := remainder ab bc ca X Y Z
  rw [e,WittCoordinates.q_vanish hj (he.left _) (he.left _),
    (((hg.right B).right C).mul he).eq_zero hj,trace_zero,add_zero,add_zero] at h
  exact h

end Jets

end
end CommutingLifts
