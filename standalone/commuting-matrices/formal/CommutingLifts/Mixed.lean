module
public import CommutingLifts.Blocks

/-!
# Mixed exterior products and polarization
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

open Matrix
variable {K I : Type*} [CommRing K] [Fintype I] [LinearOrder I]

namespace Tensor

lemma mix_add (D E : Matrix I I K) :
    L (D + E) = L D + L E + (mix D E + mix E D) := by
  ext r j
  simp only [L,mix,Matrix.add_apply,of_apply]
  ring

lemma P_add (D E : Matrix I I K) : P (D+E) = P D + P E + crossP D E := by
  ext i j
  simp only [P,crossP,Matrix.add_apply,of_apply]
  ring

variable [CharP K 2] (A D E : Matrix I I K)

lemma mix_right : mix (D * A) (E * A) = mix D E * L A := by
  ext r j
  simp only [mix,L,of_apply,Matrix.mul_apply,Finset.sum_mul_sum,← Finset.sum_add_distrib]
  rw [split_sum]
  have h (x y z w : K) : x * y * (z * w) + x * w * (z * y) = 0 := by
    rw [CharTwo.add_eq_zero]
    ring
  simp only [h,Finset.sum_const_zero,zero_add]
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma L_mul : L (D * A) = L D * L A := mix_right A D D

lemma mix_left : mix (A * D) (A * E) =
    Q A * crossP D E + (L A * mix D E + R A * (mix D E + mix E D)) := by
  ext r j
  simp only [mix,L,Q,R,crossP,of_apply,Matrix.mul_apply,Finset.sum_mul_sum,Matrix.add_apply,
    ← Finset.sum_add_distrib]
  rw [split_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    ring
  · apply Finset.sum_congr rfl
    intro i _
    ring_nf
    simp only [CharTwo.two_eq_zero,mul_zero,add_zero]

end Tensor

end
end CommutingLifts
