module
public import CommutingLifts.Blocks

/-!
# Multiplication rules for the three off-diagonal blocks
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

open Matrix
variable {K I : Type*} [CommRing K] [Fintype I] [LinearOrder I]

namespace Tensor

variable (A B : Matrix I I K)

lemma Q_mul : Q (A * B) = Q A * sqEntries B + L A * Q B := by
  ext r j
  simp only [Q,of_apply,Matrix.mul_apply,Finset.sum_mul_sum,Matrix.add_apply,sqEntries,L,mix]
  rw [split_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    ring
  · apply Finset.sum_congr rfl
    intro i _
    ring

lemma P_mul : P (A * B) = sqEntries A * P B + P A * L B := by
  ext r j
  simp only [P,of_apply,Matrix.mul_apply,Finset.sum_mul_sum,Matrix.add_apply,sqEntries,L,mix]
  rw [split_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    ring
  · apply Finset.sum_congr rfl
    intro i _
    ring

variable [CharP K 2]

lemma R_mul : R (A * B) = Q A * P B + (L A * R B + R A * L B) := by
  ext r j
  simp only [R,Q,P,L,mix,of_apply,Matrix.mul_apply,Finset.sum_mul_sum,Matrix.add_apply]
  rw [split_sum,← Finset.sum_add_distrib]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    ring
  · apply Finset.sum_congr rfl
    intro i _
    rw [← add_zero (_ + _),← CharTwo.add_self_eq_zero
      (A r.val.2 i.val.1 * A r.val.1 i.val.2 * B i.val.2 j.val.1 * B i.val.1 j.val.2)]
    ring

end Tensor

end
end CommutingLifts
