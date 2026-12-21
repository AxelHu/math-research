import CutOverlaps.OddsQuantile

/-! The costly lower half of a cumulative distribution
is small in terms of the two-draw upper tail. The upper
half is estimated directly by Cauchy--Schwarz. -/

noncomputable section
open Finset
namespace CutOverlaps.Dictionary.Odds

theorem compare_root {M z : ℝ} (pos : 0 < M) (nn : 0 ≤ z) (le : z ≤ M) :
    root M z ≤ Real.sqrt (2*(M-z)/M) +
      if z < M/2 then Real.sqrt M / Real.sqrt z else 0 := by
  unfold root
  split
  · rw [Real.sqrt_div (sub_nonneg.mpr le)]
    exact le_add_of_nonneg_of_le (Real.sqrt_nonneg _)
      (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (sub_le_self _ nn)) (Real.sqrt_nonneg _))
  rename_i hz
  rw [add_zero]
  apply Real.sqrt_le_sqrt
  rw [div_le_div_iff₀ (by linarith only [pos,hz] : 0 < z) pos]
  nlinarith only [mul_le_mul_of_nonneg_left (le_of_not_gt hz) (sub_nonneg.mpr le)]

variable {Ω : Type*} [Fintype Ω] {M : ℝ}
    (w F : Ω → ℝ) (pos : ∀ x, 0 ≤ w x)

def deficit (M : ℝ) := ∑ x, w x * (M - F x)

include pos

theorem major (m : 0 < M) (total : ∑ x, w x = M) (top : ∀ x, F x ≤ M) :
    ∑ x, w x * Real.sqrt (2*(M-F x)/M) ≤ Real.sqrt (2*deficit w F M) := by
  let g (x : Ω) := 2*(M-F x)/M
  have good (x) : 0 ≤ w x * g x :=
    mul_nonneg (pos x) (div_nonneg (mul_nonneg zero_le_two (sub_nonneg.mpr (top x))) m.le)
  calc
    _ = ∑ x, Real.sqrt (w x) * Real.sqrt (w x * g x) := by
      refine sum_congr rfl fun x _ => ?_
      rw [Real.sqrt_mul (pos x),←mul_assoc,Real.mul_self_sqrt (pos x)]
    _ ≤ Real.sqrt (∑ x, w x) * Real.sqrt (∑ x, w x * g x) :=
      Real.sum_sqrt_mul_sqrt_le _ pos good
    _ = _ := by
      rw [total,←Real.sqrt_mul m.le,deficit,mul_sum,mul_sum]
      refine congrArg Real.sqrt (sum_congr rfl fun x _ => ?_)
      unfold g
      field_simp

theorem minor (top : ∀ x, F x ≤ M) :
    M * (∑ x ∈ univ.filter (fun x => F x < M/2), w x) ≤ 2*deficit w F M := by
  rw [deficit,sum_filter,mul_sum,mul_sum]
  refine sum_le_sum fun x _ => ?_
  split
  · rename_i h
    have low : M ≤ 2*(M-F x) := by linarith only [h]
    linarith only [mul_le_mul_of_nonneg_left low (pos x)]
  rw [mul_zero]
  exact mul_nonneg zero_le_two (mul_nonneg (pos x) (sub_nonneg.mpr (top x)))

end CutOverlaps.Dictionary.Odds
