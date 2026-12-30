module
public import CommutingLifts.Cyclic

/-!
# The basic edge identity
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

open Matrix
variable {K I : Type*} [CommRing K] [Fintype I] [LinearOrder I]

namespace Tensor

/-- In characteristic two this is the commutator. -/
def bracket (A X : Matrix I I K) := A * X + X * A

def flow (A B X : Matrix I I K) := bracket A (bracket B X)

omit [LinearOrder I] in
lemma flow_flip {A B : Matrix I I K} (h : Commute A B) (X : Matrix I I K) :
    flow A B X = flow B A X := by
  simp only [flow,bracket,mul_add,add_mul,← mul_assoc]
  rw [h.eq,mul_assoc X B A,mul_assoc X A B,h.eq]
  simp only [add_assoc,add_comm,add_left_comm]

omit [LinearOrder I] in
lemma flow_split {A B : Matrix I I K} (h : Commute A B) (X : Matrix I I K) :
    flow A B X = A * B * X + X * (A * B) + (A * X * B + B * X * A) := by
  simp only [flow,bracket,mul_add,add_mul,← mul_assoc]
  rw [mul_assoc X B A,mul_assoc X A B,h.eq]
  simp only [add_assoc,add_comm,add_left_comm]

private lemma remainder_formula [CharP K 2] (M N T : Matrix I I K) (h : e M = e N) :
    q M (M+N+T) + q (M+N+T) N = q M T + q T N := by
  change q M M = q N N at h
  simp only [q_add_left,q_add_right,h]
  ring_nf
  simp [CharTwo.two_eq_zero]

theorem edge [CharP K 2] {A B : Matrix I I K} (h : Commute A B) (X : Matrix I I K) :
    trace (defect A B * sqEntries X) =
      g A (bracket B X) + g B (bracket A X) +
      (q (A * B * X) (flow A B X) + q (flow A B X) (X * (A * B))) := by
  rw [unpolarized h,flow_split h,remainder_formula _ _ _ (e_cycle (A*B) X)]
  unfold bracket
  rw [polar,polar,q_add_left,q_add_right]
  simp only [← mul_assoc]
  rw [h.eq,mul_assoc X B A,mul_assoc X A B,h.eq]
  ring_nf
  simp [CharTwo.two_eq_zero]

end Tensor

end
end CommutingLifts
