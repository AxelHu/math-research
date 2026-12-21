import CutOverlaps.QuotientChange

/-! Extend the prescribed changes on the selected axes by a
sum of rank-one maps. One radius works for the entire basis. -/
noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter
open scoped Classical RealInnerProductSpace Function
namespace CutOverlaps.Dictionary.Past.Quotient
open Transfer Packet Components Phase Dynamic
open Finset
variable {K I : Type*} [Fintype K] [Fintype I] {V : Plane K}
    {v w : I → Space K} {δ : ℝ}

namespace DualRows
variable (R : DualRows V v)
def moved (w : I → Space K) : Endo K :=
  ContinuousLinearMap.id ℝ (Space K) + ∑ i, (R.coord i).smulRight (w i - v i)

theorem moved_apply (x : Space K) :
    R.moved w x = x + ∑ i, R.coord i x • (w i - v i) := by
  simp only [moved,ContinuousLinearMap.add_apply,ContinuousLinearMap.id_apply,
    ContinuousLinearMap.sum_apply,ContinuousLinearMap.smulRight_apply]

theorem moved_axis (i : I) : R.moved w (v i) = w i := by
  rw [moved_apply,Finset.sum_eq_single i]
  · rw [R.dual,if_pos rfl,one_smul,add_sub_cancel]
  · intro j _ ne
    rw [R.dual,if_neg (Ne.symm ne),zero_smul]
  simp

include R in
theorem radius (pd : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∀ w : I → Space K, (∀ i, dist (w i) (v i) ≤ η) →
      Nonempty (Change V v w δ) := by
  let t := min (1/2) (δ/2)
  have pt : 0 < t := lt_min (by norm_num) (half_pos pd)
  have pw := R.weight_nn
  let η := t / (R.weight + 1)
  have pe : 0 < η := div_pos pt (by positivity)
  have he : R.weight * η ≤ t := by
    have h : (R.weight + 1) * η = t := mul_div_cancel₀ _ (by positivity)
    linarith only [h,pe]
  refine ⟨η,pe,?_⟩
  intro w near
  apply change_of_perturbation V pd (R.moved w) R.moved_axis
  intro x
  rw [moved_apply,add_sub_cancel_left]
  calc
    _ ≤ ∑ i, ‖R.coord i x • (w i - v i)‖ := norm_sum_le _ _
    _ ≤ ∑ i, (‖R.coord i‖ * η) * ‖x‖ := by
      refine sum_le_sum fun i _ => ?_
      rw [norm_smul,←dist_eq_norm,mul_right_comm]
      exact mul_le_mul ((R.coord i).le_opNorm x) (near i) dist_nonneg (by positivity)
    _ ≤ _ := by
      rw [←sum_mul,←sum_mul]
      exact mul_le_mul_of_nonneg_right he (norm_nonneg _)

end DualRows

end CutOverlaps.Dictionary.Past.Quotient
