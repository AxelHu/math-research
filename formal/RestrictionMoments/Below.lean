import RestrictionMoments.Fractional

/-!
# Accumulating one bin by nondecreasing individual weights
-/

namespace RestrictionMoments

noncomputable section
open Finset Module
open scoped Classical RealInnerProductSpace

variable {E : Type*} {w : E → ℝ} {v : ℝ}


def below (w : E → ℝ) (i e : E) := if w e ≤ w i then w e else 0

theorem below_nonneg (hw : ∀ i, 0 ≤ w i) (i e : E) :
    0 ≤ below w i e := by
  unfold below
  split
  · exact hw _
  · exact le_rfl

theorem half (hw : ∀ i, 0 ≤ w i) (s : Finset E) :
    (∑ i ∈ s.filter (fun i => 2 * ∑ j ∈ s, below w i j < ∑ j ∈ s, w j), w i) ≤
      (∑ j ∈ s, w j) / 2 := by
  let bad := s.filter (fun i => 2 * ∑ j ∈ s, below w i j < ∑ j ∈ s, w j)
  by_cases h : bad.Nonempty
  · obtain ⟨i, hi, hm⟩ := exists_max_image bad w h
    have h' : 2 * ∑ j ∈ s, below w i j < ∑ j ∈ s, w j := (mem_filter.mp hi).2
    refine le_trans ?_ (show (∑ j ∈ s, below w i j) ≤ (∑ j ∈ s, w j)/2 by linarith)
    conv_rhs => simp only [below, ← sum_filter]
    exact sum_le_sum_of_subset_of_nonneg
      (fun j hj => mem_filter.mpr ⟨(mem_filter.mp hj).1, hm j hj⟩)
      (fun i _ _ => hw i)
  · change (∑ i ∈ bad, w i) ≤ _
    rw [not_nonempty_iff_eq_empty.mp h, sum_empty]
    exact div_nonneg (sum_nonneg fun i _ => hw i) (by norm_num)

theorem bin_accumulation (hw : ∀ i, 0 ≤ w i) (hv : 0 < v) (s : Finset E) :
    (∑ j ∈ s, w j)^(v+1) ≤ 2 * (2 : ℝ)^v *
       ∑ i ∈ s, w i * (∑ j ∈ s, below w i j)^v := by
  let M := ∑ j ∈ s, w j
  let m (i : E) := ∑ j ∈ s, below w i j
  have hM : 0 ≤ M := sum_nonneg fun i _ => hw i
  have hm (i : E) : 0 ≤ m i := sum_nonneg fun j _ => below_nonneg hw i j
  have he (i : E) : M^v * w i ≤ (2 : ℝ)^v * (w i * (m i)^v) +
      M^v * (if 2 * m i < M then w i else 0) := by
    split
    · exact le_add_of_nonneg_left (mul_nonneg (by positivity)
        (mul_nonneg (hw i) (Real.rpow_nonneg (hm i) _)))
    · rename_i hn
      rw [mul_zero, add_zero, mul_comm (w i), ← mul_assoc, ← Real.mul_rpow (by norm_num) (hm i)]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow hM (le_of_not_gt hn) hv.le) (hw i)
  have hu := sum_le_sum (s := s) (fun i _ => he i)
  rw [← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum, ← sum_filter] at hu
  have hb := mul_le_mul_of_nonneg_left (half hw s) (Real.rpow_nonneg hM v)
  rw [Real.rpow_add_of_nonneg hM hv.le zero_le_one, Real.rpow_one]
  unfold m M at *
  linarith

variable [Fintype E]

theorem accumulate (hw : ∀ i, 0 ≤ w i) (hv : 0 < v) (g : E → ℝ) :
    realPowerSum g w (v+1) ≤ 2 * (2 : ℝ)^v *
       ∑ i, w i * mass g (below w i) (g i) ^ v := by
  have hm : ∀ i ∈ (univ : Finset E), g i ∈ univ.image g :=
    fun i hi => mem_image_of_mem g hi
  rw [← sum_fiberwise_of_maps_to hm (fun i => w i * mass g (below w i) (g i) ^ v),
    mul_sum]
  refine sum_le_sum fun t _ => ?_
  apply (bin_accumulation hw hv (univ.filter fun i => g i = t)).trans
  apply le_of_eq
  congr 1
  refine sum_congr rfl fun i hi => ?_
  rw [(mem_filter.mp hi).2]
  rfl

end
end RestrictionMoments
