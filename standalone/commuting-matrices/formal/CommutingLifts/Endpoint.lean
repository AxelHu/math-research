module
public import CommutingLifts.Exchange

/-!
# Polarization at an endpoint
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace WittCoordinates

open Matrix Tensor Multiplier
variable {K I : Type*} [CommRing K] [CharP K 2] [Fintype I] [LinearOrder I]

/-- The quadratic function used to transfer a commutator correction to its
two endpoints. -/
def endpoint (A : Matrix I I (WTwo 2 K)) (X : Matrix I I K) :=
  dir A X + q (bracket (first A) X) (first A * X)

omit [LinearOrder I] [CharP K 2] in
private lemma turn (A C D : Matrix I I K) :
    trace (bracket A D * (C * A)) = trace (bracket A C * A * D) := by
  simp only [bracket,Matrix.add_mul,trace_add]
  rw [trace_mul_comm (A*D) (C*A),mul_assoc D A (C*A),trace_mul_comm D]
  simp only [← mul_assoc]
  exact add_comm _ _

private lemma swap_turn (A C D : Matrix I I K) :
    q (bracket A D) (C * A) + q (C * A) (bracket A D) =
        trace (bracket A C * A * D) := by
  rw [q_swap,trace_bracket,zero_mul,zero_add,turn]

/-- The full polarization, retaining the term in both displacements. -/
theorem endpoint_polar (A : Matrix I I (WTwo 2 K)) (C D : Matrix I I K) :
    endpoint A (C+D) = endpoint A C + endpoint A D +
      trace (bracket (first A) C * first A * D) +
        q (bracket (first A) D) (bracket (first A) C) := by
  rw [← swap_turn]
  simp only [endpoint,dir_polar,bracket,Matrix.mul_add,Matrix.add_mul,q_add_left,q_add_right]
  ring_nf
  simp [CharTwo.two_eq_zero]

omit [CharP K 2] in
lemma residue_trace (X : Matrix I I (WTwo 2 K)) :
    residue 2 K (trace X) = trace (first X) := by
  simp only [Matrix.trace,diag_apply,map_sum]
  rfl

theorem second_sub (x y : WTwo 2 K) :
    second (x-y) = second x + second y +
      residue 2 K y * (residue 2 K x + residue 2 K y) := by
  have h := second_add (x-y) y
  rw [sub_add_cancel,map_sub,CharTwo.sub_eq_add (residue 2 K x)] at h
  rw [h]
  ring_nf
  simp [CharTwo.two_eq_zero]

end WittCoordinates

end
end CommutingLifts
