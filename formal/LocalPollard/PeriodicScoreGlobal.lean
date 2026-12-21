import LocalPollard.PeriodicScoreFull
import LocalPollard.PeriodicScoreShort

/-! Global values and their unique optimizing phases. -/

open Set
noncomputable section

namespace LocalPollard.PeriodicScore

def periodTheta : ℝ := (27-3*Real.sqrt 17)/32

def periodPeak : ℝ := (51*Real.sqrt 17-107)/1024

private theorem sqrt17_sq : (Real.sqrt 17)^2 = 17 := Real.sq_sqrt (by norm_num)

private theorem sqrt17_bounds : 4 < Real.sqrt 17 ∧ Real.sqrt 17 < 5 := by
  constructor
  · by_contra! h
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg 17) h 2
    linarith only [hsq,sqrt17_sq]
  · by_contra! h
    have hsq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 5) h 2
    linarith only [hsq,sqrt17_sq]

theorem periodTheta_range : 0 < periodTheta ∧ periodTheta < 1/2 := by
  unfold periodTheta
  constructor <;> linarith only [sqrt17_bounds.1,sqrt17_bounds.2]

theorem periodTheta_mem : periodTheta ∈ Icc (0 : ℝ) 1 :=
  ⟨periodTheta_range.1.le, by linarith only [periodTheta_range.2]⟩

theorem periodPeak_gt : 1/16 < periodPeak := by
  unfold periodPeak
  linarith only [sqrt17_bounds.1]

/-- The cubic gap from the peak factors with a repeated root. -/
theorem period_gap (θ : ℝ) :
    (9-8*θ)*periodPeak - 4*θ*(1-θ)^2 =
      4*(θ-periodTheta)^2*(2-2*periodTheta-θ) := by
  unfold periodPeak periodTheta
  linear_combination (-9*(48*θ+3*Real.sqrt 17-49)/4096) * sqrt17_sq

theorem periodValue_at_peak : periodValue periodTheta = periodPeak := by
  have hd : 0 < 9-8*periodTheta := by linarith only [periodTheta_range.2]
  rw [periodValue, if_pos (by linarith only [periodTheta_range.2] : periodTheta ≤ 3/4)]
  apply (div_eq_iff hd.ne').mpr
  have h := period_gap periodTheta
  rw [sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, zero_mul] at h
  linarith only [h]

theorem periodPoint_at_peak : periodPoint periodTheta = (9-Real.sqrt 17)/16 := by
  have hd : 0 < 9-8*periodTheta := by linarith only [periodTheta_range.2]
  rw [periodPoint, if_pos (by linarith only [periodTheta_range.2] : periodTheta ≤ 3/4)]
  apply (div_eq_iff hd.ne').mpr
  unfold periodTheta
  linear_combination (3/64) * sqrt17_sq

theorem periodValue_lt {θ : ℝ} (hne : θ ≠ periodTheta) :
    periodValue θ < periodPeak := by
  unfold periodValue
  split
  · rename_i h
    apply (div_lt_iff₀ (by linarith only [h] : 0 < 9-8*θ)).mpr
    have hp := mul_pos (mul_pos (by norm_num : (0 : ℝ) < 4)
      (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)))
      (by linarith only [h,periodTheta_range.2] : 0 < 2-2*periodTheta-θ)
    linarith only [hp,period_gap θ]
  · rename_i h
    linarith only [h,periodPeak_gt]

theorem periodValue_le (θ : ℝ) : periodValue θ ≤ periodPeak := by
  rcases eq_or_ne θ periodTheta with rfl|hne
  · exact periodValue_at_peak.le
  · exact (periodValue_lt hne).le

theorem periodValue_eq_iff (θ : ℝ) : periodValue θ = periodPeak ↔ θ = periodTheta := by
  constructor
  · intro h
    exact by_contra fun hn => (periodValue_lt hn).ne h
  · rintro rfl
    exact periodValue_at_peak

theorem period_global :
    IsGreatest (periodValue '' Icc (0 : ℝ) 1) ((51*Real.sqrt 17-107)/1024) := by
  refine ⟨⟨periodTheta, periodTheta_mem, periodValue_at_peak⟩, ?_⟩
  rintro _ ⟨θ,_,rfl⟩
  exact periodValue_le θ

theorem period_score_global :
    IsGreatest ((fun v : ℝ × ℝ => periodScore v.1 v.2) ''
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (1/3))) ((51*Real.sqrt 17-107)/1024) := by
  refine ⟨⟨(periodTheta,periodPoint periodTheta), ⟨periodTheta_mem,
    periodPoint_mem periodTheta_mem⟩, (periodScore_at_point periodTheta_mem).trans
      periodValue_at_peak⟩, ?_⟩
  rintro _ ⟨v,hv,rfl⟩
  exact (periodScore_le hv.1 hv.2.1).trans (periodValue_le v.1)

theorem shortValue_at_peak : shortValue (3/8) = 1/16 := by
  norm_num [shortValue]

theorem shortPoint_at_peak : shortPoint (3/8) = 1/4 := by
  norm_num [shortPoint]

theorem shortValue_lt {θ : ℝ} (hθ : θ ≤ 1) (hne : θ ≠ 3/8) :
    shortValue θ < 1/16 := by
  unfold shortValue
  split
  · linarith only [sq_pos_of_ne_zero (sub_ne_zero.mpr hne)]
  · rename_i h
    have hsq := pow_le_pow_left₀ (sub_nonneg.mpr hθ)
      (by linarith only [h] : 1-θ ≤ 2/5) 2
    linarith only [hsq]

theorem shortValue_le {θ : ℝ} (hθ : θ ≤ 1) : shortValue θ ≤ 1/16 := by
  rcases eq_or_ne θ (3/8) with rfl|hne
  · exact shortValue_at_peak.le
  · exact (shortValue_lt hθ hne).le

theorem shortValue_eq_iff {θ : ℝ} (hθ : θ ≤ 1) :
    shortValue θ = 1/16 ↔ θ = 3/8 := by
  constructor
  · intro h
    exact by_contra fun hn => (shortValue_lt hθ hn).ne h
  · rintro rfl
    exact shortValue_at_peak

theorem short_global :
    IsGreatest (shortValue '' Icc (0 : ℝ) 1) (1/16) := by
  refine ⟨⟨3/8, by norm_num [mem_Icc], shortValue_at_peak⟩, ?_⟩
  rintro _ ⟨θ,hθ,rfl⟩
  exact shortValue_le hθ.2

theorem short_score_global :
    IsGreatest ((fun v : ℝ × ℝ => shortScore v.1 v.2) ''
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) (1/16) := by
  have hθ : (3/8 : ℝ) ∈ Icc 0 1 := by norm_num [mem_Icc]
  refine ⟨⟨(3/8,shortPoint (3/8)), ⟨hθ, shortPoint_mem hθ⟩,
    (shortScore_at_point hθ).trans shortValue_at_peak⟩, ?_⟩
  rintro _ ⟨v,hv,rfl⟩
  exact (shortScore_le hv.1 hv.2).trans (shortValue_le hv.1.2)

end LocalPollard.PeriodicScore
