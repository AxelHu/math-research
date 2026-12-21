import BooleanLayers.Table

/-! The exact scalar constant for an escort of fixed order. -/

noncomputable section
namespace BooleanLayers

open Real

def center (q : ℝ) := q/(2*q-1)
def coefficient (q : ℝ) := center q ^ (q/(q-1)) * (1-center q)

variable {q t : ℝ}

theorem center_bounds (hq : 1 < q) : 0 < center q ∧ center q < 1 := by
  have h : 0 < 2*q-1 := by linarith
  unfold center
  exact ⟨div_pos (by linarith) h,(div_lt_one h).mpr (by linarith)⟩

theorem exponent_gt_one (hq : 1 < q) : 1 < q/(q-1) :=
  (one_lt_div (sub_pos.mpr hq)).mpr (by linarith)

theorem coefficient_lt (hq : 1 < q) : coefficient q < 1/4 := by
  obtain ⟨h₀,h₁⟩ := center_bounds hq
  have ht := Real.rpow_lt_rpow_of_exponent_gt h₀ h₁ (exponent_gt_one hq)
  rw [Real.rpow_one] at ht
  unfold coefficient
  apply (mul_lt_mul_of_pos_right ht (sub_pos.mpr h₁)).trans_le
  nlinarith [sq_nonneg (center q-1/2)]

theorem tangent_cancel (hq : 1 < q) (t : ℝ) :
    q/(q-1) * (t/center q - 1) + ((1-t)/(1-center q) - 1) = 0 := by
  have hq₀ : 0 < q := by linarith
  have hq₁ : 0 < q-1 := sub_pos.mpr hq
  have hd : 0 < 2*q-1 := by linarith
  have e : 1-center q = (q-1)/(2*q-1) := by
    unfold center
    rw [eq_div_iff hd.ne',sub_mul,div_mul_cancel₀ _ hd.ne']
    ring
  rw [e,center]
  field_simp
  ring

theorem coefficient_bound (hq : 1 < q) (ht : 0 < t) (hu : t ≤ 1) :
    t ^ (q/(q-1)) * (1-t) ≤ coefficient q := by
  obtain ⟨hv,hv'⟩ := center_bounds hq
  have hb : 0 < q/(q-1) := lt_trans zero_lt_one (exponent_gt_one hq)
  have hw := sub_pos.mpr hv'
  have hc := Real.rpow_pos_of_pos hv (q/(q-1))
  unfold coefficient
  rcases hu.eq_or_lt with rfl|hlt
  · rw [sub_self,mul_zero]
    exact (mul_pos hc hw).le
  have hs := sub_pos.mpr hlt
  have ha := Real.rpow_pos_of_pos ht (q/(q-1))
  apply (Real.log_le_log_iff (mul_pos ha hs) (mul_pos hc hw)).mp
  rw [Real.log_mul ha.ne' hs.ne', Real.log_mul hc.ne' hw.ne',
    Real.log_rpow ht,Real.log_rpow hv]
  have h₁ := Real.log_le_sub_one_of_pos (div_pos ht hv)
  have h₂ := Real.log_le_sub_one_of_pos (div_pos hs hw)
  rw [Real.log_div ht.ne' hv.ne'] at h₁
  rw [Real.log_div hs.ne' hw.ne'] at h₂
  linarith only [mul_le_mul_of_nonneg_left h₁ hb.le,h₂,tangent_cancel hq t]

end BooleanLayers
