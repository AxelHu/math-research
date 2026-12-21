import LocalPollard.MeshWitnessReal

/-! Continuity and sharp extrema of the attainable coefficient. -/

open Set
noncomputable section

open TerminalDensity TerminalDensity.LocalAdd
namespace LocalPollard.MeshWitness

open PeriodicScore

variable {η : ℝ}

private theorem cont_period : Continuous periodValue := by
  unfold periodValue
  apply continuous_if_le continuous_id continuous_const
  · apply ContinuousOn.div (by fun_prop) (by fun_prop)
    intro x hx
    change x ≤ 3/4 at hx
    linarith only [hx]
  · fun_prop
  · intro x hx
    change x = 3/4 at hx
    subst x
    norm_num

theorem leading_continuous : ContinuousOn leading (Icc (0:ℝ) 1) := by
  have ht : ContinuousOn (fun x : ℝ =>
      if x ≤ lateCut then periodValue x else 1/(16*(2-x))) (Icc 0 1) := by
    apply ContinuousOn.if
    · intro x hx
      have he : x = lateCut := frontier_Iic_subset lateCut hx.2
      subst x
      exact late_cross
    · exact cont_period.continuousOn
    · apply ContinuousOn.div continuousOn_const (by fun_prop)
      intro x hx
      linarith only [hx.1.2]
  unfold leading
  apply ContinuousOn.if
  · intro x hx
    have he : x = earlyCut := frontier_Iic_subset earlyCut hx.2
    subst x
    rw [if_pos cut_lt.le]
    exact early_cross
  · apply ContinuousOn.div continuousOn_const (by fun_prop)
    intro x hx
    have he : x ∈ closure (Iic earlyCut) := hx.2
    rw [isClosed_Iic.closure_eq] at he
    linarith only [mem_Iic.mp he,earlyCut_bounds.2]
  · exact ht.mono inter_subset_left

theorem leading_zero : leading 0 = 1/16 := by
  rw [leading_early (by linarith only [earlyCut_bounds.1] : 0 ≤ earlyCut)]
  norm_num

theorem leading_one : leading 1 = 1/16 := by
  rw [leading_late (by linarith only [lateCut_bounds.2] : lateCut ≤ 1)]
  norm_num

theorem leading_first_bound (hη : η ∈ Icc (0:ℝ) (3/4)) : 1/16 ≤ leading η := by
  rcases le_total η earlyCut with hl | hl
  · rw [leading_early hl]
    exact one_div_le_one_div_of_le (by linarith only [hη.2]) (by linarith only [hη.1])
  rw [leading_middle ⟨hl,hη.2⟩]
  apply (le_div_iff₀ (by linarith only [hη.2] : 0 < 9-8*η)).mpr
  have hq : 0 ≤ 20*η-16*η^2-3 := by
    have hp := mul_nonneg (show 0 ≤ η-1/4 by linarith only [earlyCut_bounds.1,hl])
      (sub_nonneg.mpr hη.2)
    linarith only [hp,earlyCut_bounds.1,hl]
  linarith only [mul_nonneg (show 0 ≤ 3-4*η by linarith only [hη.2]) hq]

theorem leading_at_minimum : leading lateCut = (Real.sqrt 2-1)/8 := by
  rw [leading_tail ⟨lateCut_bounds.1.le, le_rfl⟩,lateCut]
  ring

theorem leading_strict_minimum (hη : η ∈ Icc (0:ℝ) 1) (hne : η ≠ lateCut) :
    (Real.sqrt 2-1)/8 < leading η := by
  rw [← leading_at_minimum]
  rcases le_total η (3/4) with hl | hl
  · rw [leading_tail ⟨lateCut_bounds.1.le,le_rfl⟩]
    linarith only [lateCut_bounds.1,leading_first_bound ⟨hη.1,hl⟩]
  rcases lt_or_gt_of_ne hne with ht | ht
  · rw [leading_tail ⟨hl,ht.le⟩,leading_tail ⟨lateCut_bounds.1.le,le_rfl⟩]
    linarith only [ht]
  rw [leading_late ht.le,leading_late le_rfl]
  exact one_div_lt_one_div_of_lt (by linarith only [hη.2]) (by linarith only [ht])

theorem leading_minimum : IsLeast (leading '' Icc (0:ℝ) 1) ((Real.sqrt 2-1)/8) := by
  refine ⟨⟨lateCut,⟨by linarith only [lateCut_bounds.1],
    by linarith only [lateCut_bounds.2]⟩,leading_at_minimum⟩,?_⟩
  rintro _ ⟨η,hη,rfl⟩
  rcases eq_or_ne η lateCut with rfl | hne
  · exact leading_at_minimum.ge
  exact (leading_strict_minimum hη hne).le

private theorem peak_range : earlyCut < periodTheta ∧ periodTheta < lateCut := by
  have hs : Real.sqrt 17 < 5 := by
    nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 17),Real.sqrt_nonneg 17]
  refine ⟨?_,by linarith only [periodTheta_range.2,lateCut_bounds.1]⟩
  unfold periodTheta
  linarith only [hs,earlyCut_bounds.2]

theorem leading_at_maximum : leading periodTheta = periodPeak :=
  (leading_exact ⟨peak_range.1.le,peak_range.2.le⟩).trans periodValue_at_peak

theorem leading_strict_maximum (hη : η ∈ Icc (0:ℝ) 1) (hne : η ≠ periodTheta) :
    leading η < periodPeak := by
  rcases le_total η earlyCut with hl | hl
  · rw [leading_early hl]
    have he : 1/(16*(1-earlyCut)) < periodPeak :=
      early_cross.trans_lt (periodValue_lt peak_range.1.ne)
    exact lt_of_le_of_lt (one_div_le_one_div_of_le
      (by linarith only [earlyCut_bounds.2]) (by linarith only [hl])) he
  rcases le_total η lateCut with ht | ht
  · rw [leading_exact ⟨hl,ht⟩]
    exact periodValue_lt hne
  rw [leading_late ht]
  exact lt_of_le_of_lt (one_div_le_one_div_of_le
    (by norm_num) (by linarith only [hη.2])) periodPeak_gt

theorem leading_maximum : IsGreatest (leading '' Icc (0:ℝ) 1) periodPeak := by
  refine ⟨⟨periodTheta,periodTheta_mem,leading_at_maximum⟩,?_⟩
  rintro _ ⟨η,hη,rfl⟩
  rcases eq_or_ne η periodTheta with rfl | hne
  · exact leading_at_maximum.le
  exact (leading_strict_maximum hη hne).le

end LocalPollard.MeshWitness
