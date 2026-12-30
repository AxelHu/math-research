module
public import CommutingLifts.Edge

/-!
# The polar form of the second coefficient
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

open Matrix
variable {K I : Type*} [CommRing K] [Fintype I] [LinearOrder I]

namespace Multiplier

open Tensor
variable [CharP K 2]

/-- Polarization of the second coefficient in characteristic two. -/
theorem q_swap (X Y : Matrix I I K) :
    q X Y + q Y X = trace X * trace Y + trace (X * Y) := by
  have h : trace X * trace Y + trace (X * Y) =
      ∑ i, ∑ j, (X i i * Y j j + X i j * Y j i) := by
    simp only [Matrix.trace,diag_apply,Matrix.mul_apply,Finset.sum_mul_sum,
      Finset.sum_add_distrib]
  rw [h,split_sum]
  simp only [CharTwo.add_self_eq_zero,Finset.sum_const_zero,zero_add]
  simp only [q,Matrix.trace,mix,diag_apply,of_apply,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

omit [LinearOrder I] in
theorem trace_bracket (A X : Matrix I I K) : trace (bracket A X) = 0 := by
  rw [bracket,trace_add,trace_mul_comm A X,CharTwo.add_self_eq_zero]

omit [LinearOrder I] [CharP K 2] in
theorem cycle_bracket (T D E : Matrix I I K) :
    trace (T * E * bracket T D) = trace (T * bracket T E * D) := by
  simp only [bracket,Matrix.mul_add,Matrix.add_mul,trace_add,← mul_assoc]
  rw [trace_mul_cycle (T*E) D T,mul_assoc T T E]
  simp only [← mul_assoc,add_comm]

lemma q_bracket (T D E : Matrix I I K) :
    q (T*E) (bracket T D) + q (bracket T D) (T*E) = trace (T * bracket T E * D) := by
  rw [q_swap,trace_bracket,mul_zero,zero_add,cycle_bracket]

end Multiplier

end
end CommutingLifts
