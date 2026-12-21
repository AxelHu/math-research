import BarrierPhase.Geometry

/-!
# A padded upper profile
-/

namespace BarrierPhase

open Real

noncomputable section

def factor (p x : ℝ) := exp p * exp (-x)

def upper (w A p y : ℝ) :=
  if y ≤ 0 then
    if p ≤ w-p+y then factor p (w-p+y)*profile w A (w-p+y) else 1
  else 0

structure Padding (w A p : ℝ) : Prop where
  left : 1 ≤ p
  right : 2*p ≤ w
  amp : 2*|A| ≤ w

namespace Padding

variable {w A p : ℝ} (H : Padding w A p)
include H

theorem wide : 0 < w := by linarith [H.left,H.right]

theorem value {y : ℝ} (hy : y ≤ 0) (hx : p ≤ w-p+y) :
    1 ≤ profile w A (w-p+y) ∧ profile w A (w-p+y) ≤ 8*w := by
  have hx₁ : 0 ≤ w-p+y := by linarith [H.left]
  have hx₂ : w-p+y ≤ w := by linarith [H.left]
  have hm : 1 ≤ min (w-p+y) (w-(w-p+y)) := le_min (by linarith [H.left])
    (by linarith [H.left])
  obtain ⟨h₁,h₂⟩ := interval_profile H.wide H.amp hx₁ hx₂
  exact ⟨hm.trans h₁, by linarith [min_le_left (w-p+y) (w-(w-p+y))]⟩

theorem nonneg (y : ℝ) : 0 ≤ upper w A p y := by
  unfold upper
  split
  · rename_i hy
    split
    · rename_i hx
      exact mul_nonneg (by unfold factor; positivity)
        (zero_le_one.trans (H.value hy hx).1)
    · exact zero_le_one
  · exact le_rfl

theorem lower (y : ℝ) (hy : y ≤ 0) :
    1 ≤ exp w*upper w A p y := by
  rw [upper,if_pos hy]
  split
  · rename_i hx
    rw [← mul_assoc,factor,← exp_add,← exp_add]
    exact one_le_mul_of_one_le_of_one_le (one_le_exp_iff.mpr (by linarith [H.left]))
      (H.value hy hx).1
  · rw [mul_one]
    exact one_le_exp_iff.mpr H.wide.le

theorem extension (y : ℝ) (hx : 1 ≤ w-p+y) (hx' : w-p+y ≤ w-1) :
    upper w A p y ≤ factor p (w-p+y)*profile w A (w-p+y) := by
  have hm : 1 ≤ min (w-p+y) (w-(w-p+y)) := le_min hx (by linarith)
  have hs := hm.trans (interval_profile H.wide H.amp (by linarith) (by linarith)).1
  unfold upper
  split
  · split
    · exact le_rfl
    · rename_i h
      unfold factor
      rw [← exp_add]
      exact one_le_mul_of_one_le_of_one_le (one_le_exp_iff.mpr (by linarith)) hs
  · exact mul_nonneg (by unfold factor; positivity) (zero_le_one.trans hs)

theorem initial : upper w A p 0 ≤ exp (2*p-w)*(8*p) := by
  have hx : p ≤ w-p := by linarith [H.right]
  have hp := (interval_profile H.wide H.amp (x := w-p)
    (by linarith [H.left]) (by linarith [H.left])).2
  rw [upper,if_pos le_rfl,add_zero,if_pos hx,factor,← exp_add,
    show p+ -(w-p) = 2*p-w by ring]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  linarith [min_le_right (w-p) (w-(w-p))]

end Padding

def rate (w : ℝ) := 1 - (w⁻¹)^2 / (8*w)

theorem rate_bounds {w : ℝ} (hw : 1 ≤ w) : 0 ≤ rate w ∧ rate w < 1 := by
  have hp : 0 < w := by linarith
  unfold rate
  refine ⟨sub_nonneg.mpr ?_,sub_lt_self _ (by positivity)⟩
  rw [div_le_iff₀ (by positivity)]
  have hi : w⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hw
  linarith [pow_le_pow_left₀ (inv_pos.mpr hp).le hi 2]

theorem profile_contraction {w P δ E : ℝ} (hw : 0 < w)
    (hd : 0 ≤ δ) (hp : P ≤ 8*w) (hm : E + (w⁻¹)^2 ≤ exp (-δ)*P) :
    exp δ*E ≤ rate w*P := by
  have h := mul_le_mul_of_nonneg_left hm (exp_pos δ).le
  rw [← mul_assoc,← exp_add,add_neg_cancel,exp_zero,one_mul] at h
  have h' := le_mul_of_one_le_left (sq_nonneg w⁻¹) (one_le_exp_iff.mpr hd)
  have h'' : (w⁻¹)^2/(8*w)*P ≤ (w⁻¹)^2 := by
    calc
      _ ≤ (w⁻¹)^2/(8*w)*(8*w) :=
        mul_le_mul_of_nonneg_left hp (by positivity)
      _ = _ := div_mul_cancel₀ _ (by positivity)
  rw [rate]
  linarith only [h,h',h'']

end

end BarrierPhase
