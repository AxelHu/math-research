import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Once the displacement tolerance and strict bit-information gap
are fixed, one discrete shift resolution works uniformly on the annulus. -/
noncomputable section
namespace MultiplicativeConvolutions.JumpShiftResolution

theorem exists_jump_shift_resolution (M D : ℕ) (δ κ : ℝ) (hδ : 0<δ) (hκ : 0<κ) :
    ∃ q : ℕ,0<q ∧ (((q:ℝ)^2+1)⁻¹≤δ) ∧
      (M:ℝ)/((q:ℝ)^2+1)<1/(q:ℝ) ∧ (D:ℝ)*Real.log 2≤(q:ℝ)*κ/2 := by
  obtain ⟨q,hq⟩ := exists_nat_gt (max (max (1:ℝ) (M:ℝ)) (max δ⁻¹ (2*(D:ℝ)*Real.log 2/κ)))
  have hq₁ : (1:ℝ)<q := (le_max_left _ _).trans_lt ((le_max_left _ _).trans_lt hq)
  have hMq : (M:ℝ)<q := (le_max_right _ _).trans_lt ((le_max_left _ _).trans_lt hq)
  have hδq : δ⁻¹<(q:ℝ) := (le_max_left _ _).trans_lt ((le_max_right _ _).trans_lt hq)
  have hκq : 2*(D:ℝ)*Real.log 2/κ<(q:ℝ) := (le_max_right _ _).trans_lt ((le_max_right _ _).trans_lt hq)
  have hq₀ : (0:ℝ)<q := zero_lt_one.trans hq₁
  have hP : (0:ℝ)<(q:ℝ)^2+1 := by positivity
  refine ⟨q,Nat.cast_pos.mp hq₀,?_,?_,?_⟩
  · apply (inv_le_comm₀ hP hδ).mpr
    exact hδq.le.trans (by nlinarith only [mul_nonneg (sub_nonneg.mpr hq₁.le) hq₀.le])
  · rw [div_lt_div_iff₀ hP hq₀,one_mul]
    nlinarith only [mul_lt_mul_of_pos_right hMq hq₀]
  · have hA := (div_lt_iff₀ hκ).mp hκq
    linarith only [hA]

end MultiplicativeConvolutions.JumpShiftResolution
