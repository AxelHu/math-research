import FourierEnvelopes.Allocation

/-!
# Summing fourth-order defects at two cells
-/

namespace FourierEnvelopes

noncomputable section
open Finset
open scoped Classical

variable {I H : Type*} [Fintype I] [Fintype H]
variable {W : H → H → ℝ} {A D : I → H → ℝ} {R : ℝ}

def overlap (b : I → H → ℝ) (i j : I) : ℝ := ∑ h, (b i h)^2 * (b j h)^2

theorem overlap_total (b : I → H → ℝ) :
    ∑ i, ∑ j, overlap b i j = ∑ h, (∑ i, (b i h)^2)^2 := by
  unfold overlap
  calc
    _ = ∑ i, ∑ h, ∑ j, (b i h)^2 * (b j h)^2 := by
      exact sum_congr rfl fun _ _ => sum_comm
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun h _ => ?_
      rw [sq, sum_mul]
      simp_rw [mul_sum]

theorem Allocation.overlap_bound (p : Allocation W A D R) :
    ∑ i, ∑ j, overlap (profile W A D) i j ≤ Fintype.card I * R^4 := by
  let b := profile W A D
  rw [overlap_total]
  calc
    _ ≤ ∑ h, R^2 * ∑ i, (b i h)^2 := by
      refine sum_le_sum fun h _ => ?_
      rw [sq]
      exact mul_le_mul_of_nonneg_right (p.column_sq h) (sum_nonneg fun _ _ => sq_nonneg _)
    _ = R^2 * ∑ i, ∑ h, (b i h)^2 := by rw [← mul_sum, sum_comm]
    _ ≤ R^2 * ∑ _i : I, R^2 :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => p.row_sq i) (sq_nonneg _)
    _ = _ := by simp only [sum_const, card_univ, nsmul_eq_mul]; ring

variable [DecidableEq I]

theorem Allocation.kernel_bound (p : Allocation W A D R) {C L η : ℝ} (hC : 0 ≤ C)
    {K : I → I → ℂ}
    (hK : ∀ i j, ‖K i j‖ ≤ (if i = j then L else 0) + C * overlap (profile W A D) i j + η) :
    ∑ i, ∑ j, ‖K i j‖ ≤ Fintype.card I * (L + C*R^4) + Fintype.card I * (Fintype.card I * η) := by
  calc
    _ ≤ ∑ i, ∑ j, ((if i = j then L else 0) + C * overlap (profile W A D) i j + η) :=
      sum_le_sum fun i _ => sum_le_sum fun j _ => hK i j
    _ = Fintype.card I * L + C * (∑ i, ∑ j, overlap (profile W A D) i j) +
        Fintype.card I * (Fintype.card I * η) := by
      simp_rw [sum_add_distrib, ← mul_sum]
      simp
    _ ≤ Fintype.card I * L + C * (Fintype.card I * R^4) + Fintype.card I * (Fintype.card I * η) :=
      add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left p.overlap_bound hC)) le_rfl
    _ = _ := by ring

end
end FourierEnvelopes
