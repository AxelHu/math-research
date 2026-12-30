module
public import CommutingLifts.Endpoint

/-!
# A formula for the full mixed-characteristic commutator
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace WittCoordinates

open Matrix Tensor Multiplier
variable {K I : Type*} [CommRing K] [CharP K 2] [Fintype I] [LinearOrder I]

/-- A term quadratic in displacements, with their order fixed. -/
def side (A a b : Matrix I I K) :=
  q (a * bracket A b) (bracket A a * b)

private lemma orient (A a b : Matrix I I K) :
    e (A * (a*b)) + q (a*b*A) (a*A*b) + q (a*A*b) (A*a*b) +
        q (bracket A (a*b)) (A * (a*b)) =
    side A a b + e (a*A*b) := by
  simp only [side,e,bracket,Matrix.add_mul,Matrix.mul_add,← mul_assoc,q_add_left,q_add_right]
  ring_nf
  simp [CharTwo.two_eq_zero]

private lemma both (A a b : Matrix I I (WTwo 2 K)) :
    second (trace (A*(a*b))) + second (trace (A*(b*a))) =
      endpoint A (first a * first b) + endpoint A (first b * first a) +
      dir a (bracket (first A) (first b)) + dir b (bracket (first A) (first a)) +
      side (first A) (first a) (first b) + side (first A) (first b) (first a) +
      e (first a * first A * first b) + e (first b * first A * first a) := by
  have hd (X Y Z : Matrix I I K) :
      side X Y Z = e (X*(Y*Z)) + q (Y*Z*X) (Y*X*Z) + q (Y*X*Z) (X*Y*Z) +
        q (bracket X (Y*Z)) (X*(Y*Z)) + e (Y*X*Z) := by
    rw [orient,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  simp only [exchange,dir_mul,map_mul,endpoint,hd]
  have hv (X Y : Matrix I I K) : bracket X Y = Y*X + X*Y := add_comm _ _
  rw [hv (first A) (first b),hv (first A) (first a)]
  simp only [dir_polar,← mul_assoc]
  ring_nf
  simp [CharTwo.two_eq_zero]

private lemma carry_trace (A a b : Matrix I I K) :
    e (a*A*b) + e (b*A*a) +
        trace (A * (b*a)) * (trace (A * (a*b)) + trace (A * (b*a))) =
      e (bracket A a * b) + trace (bracket A a * b * (a*A*b)) := by
  have he : e (b*A*a) = e (A*a*b) := by rw [mul_assoc,e_cycle b]
  have ht : trace (A * (b*a)) = trace (a*A*b) := by
    rw [← mul_assoc,trace_mul_comm _ a,mul_assoc a]
  have hs : bracket A a * b = A*a*b + a*A*b := Matrix.add_mul _ _ _
  rw [he,ht,← mul_assoc,hs,e_add,q_swap,Matrix.add_mul,trace_add]
  have hu : trace (a*A*b) * trace (a*A*b) + trace (a*A*b * (a*A*b)) = 0 := by
    rw [← q_swap,CharTwo.add_self_eq_zero]
  have hq := neg_eq_iff_add_eq_zero.mpr hu
  rw [CharTwo.neg_eq] at hq
  rw [← hq]
  ring_nf
  simp [CharTwo.two_eq_zero]

omit [LinearOrder I] in
private lemma move_trace (A a b : Matrix I I K) :
    trace (bracket A a * b * (a*A*b)) =
      trace (bracket A a * A * b * a * b) +
      trace (bracket A a * b * (bracket A a * b)) +
      trace (bracket A a * bracket A b * a * b) := by
  simp only [bracket,Matrix.add_mul,Matrix.mul_add,trace_add,← mul_assoc]
  ring_nf
  simp [CharTwo.two_eq_zero]

/-- Every term discarded by the precision estimate is retained here. -/
def obstructionError (A a b : Matrix I I (WTwo 2 K)) : K :=
  let X := first A
  let Y := first a
  let Z := first b
  dir a (bracket X Z) + dir b (bracket X Y) +
    side X Y Z + side X Z Y + e (bracket X Y * Z) +
    trace (bracket X Y * Z * (bracket X Y * Z)) +
    trace (bracket X Y * bracket X Z * Y * Z)

/-- No commutation or order hypotheses are imposed in the full identity. -/
theorem commutator (A a b : Matrix I I (WTwo 2 K)) :
    second (trace (A * (a*b - b*a))) =
      endpoint A (first a * first b) + endpoint A (first b * first a) +
      trace (bracket (first A) (first a) * first A * first b * first a * first b) +
      obstructionError A a b := by
  rw [Matrix.mul_sub,trace_sub,second_sub,both,residue_trace,residue_trace]
  simp only [map_mul]
  rw [add_assoc _ (e _),add_assoc _ (e _),← add_assoc (e _),carry_trace,move_trace]
  unfold obstructionError
  dsimp only
  ac_rfl

end WittCoordinates

end
end CommutingLifts
