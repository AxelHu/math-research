import CutOverlaps.Retention
import CutOverlaps.MeasureComparison
import CutOverlaps.Localized
import Mathlib.Probability.ConditionalProbability

/-! Conditioning the comparison experiment costs a constant.
Only the retained word probabilities need a reverse inequality. -/

noncomputable section
open MeasureTheory Set
namespace CutOverlaps.Grid

variable {Ω : Type*} [MeasurableSpace Ω] {A G B T : Set Ω}
    {μ P : Measure Ω} {W H : Cells Ω} {β D : ℝ}

theorem conditional_real (μ : Measure Ω) (h : MeasurableSet T) (E : Set Ω) :
    (ProbabilityTheory.cond μ T).real E = μ.real (T ∩ E) / μ.real T := by
  rw [measureReal_def,ProbabilityTheory.cond_apply h,ENNReal.toReal_mul,
    ENNReal.toReal_inv,mul_comm,div_eq_mul_inv]
  rfl

theorem conditioned_prob [IsFiniteMeasure μ] (h : 0 < μ.real T) :
    IsProbabilityMeasure (ProbabilityTheory.cond μ T) := by
  apply ProbabilityTheory.cond_isProbabilityMeasure
  intro he
  exact h.ne' (by rw [measureReal_def,he,ENNReal.toReal_zero])

variable [IsFiniteMeasure μ] [IsFiniteMeasure P]

theorem Regular.volume (d : Regular μ W H A G B β) :
    μ.real A ≤ 2 * μ.real (trim μ W H A G B β) := by
  rw [←W.mass_sum μ d.mA,←W.mass_sum μ d.trim_measurable,Finset.mul_sum]
  refine Finset.sum_le_sum fun U hU => ?_
  rcases (A ∩ U).eq_empty_or_nonempty with h|⟨x,hx⟩
  · rw [h,measureReal_empty]
    exact mul_nonneg (by norm_num) measureReal_nonneg
  rw [←W.eq_of_mem hU hx.2]
  exact (measureReal_mono inter_subset_right).trans (d.word hx.1)

omit [IsFiniteMeasure μ] in
theorem conditioned_bound (hT : MeasurableSet T) (large : 1/4 ≤ μ.real T) (E : Set Ω) :
    (ProbabilityTheory.cond μ T).real E ≤ 4 * μ.real (T ∩ E) := by
  rw [conditional_real _ hT]
  have h : 0 < μ.real T := lt_of_lt_of_le (by norm_num) large
  apply (div_le_iff₀ h).mpr
  have a := mul_le_mul_of_nonneg_left large (show 0 ≤ μ.real (T ∩ E) from measureReal_nonneg)
  linarith only [a]

theorem conditioned_actual (ac : μ ≪ P) (hD : 0 ≤ D)
    (hT : MeasurableSet T) (large : 1/4 ≤ μ.real T) (safe : T ⊆ (high P μ D)ᶜ) :
    Cells.Dominates P (ProbabilityTheory.cond μ T) (4*D) := by
  intro E hE
  have a := localized ac hD (hT.inter hE) (inter_subset_left.trans safe)
  rw [inter_compl_self,measureReal_empty,add_zero] at a
  rw [mul_assoc]
  exact (conditioned_bound hT large E).trans (mul_le_mul_of_nonneg_left
    (a.trans (mul_le_mul_of_nonneg_left (measureReal_mono inter_subset_right) hD)) (by norm_num))

theorem conditioned_reference (hT : MeasurableSet T) (large : 1/4 ≤ μ.real T) :
    Cells.Dominates μ (ProbabilityTheory.cond μ T) 4 := by
  intro E _
  exact (conditioned_bound hT large E).trans
    (mul_le_mul_of_nonneg_left (measureReal_mono inter_subset_right) (by norm_num))

theorem matched_cells (mA : MeasurableSet A) (stable : ∀ x ∈ A, W.atPoint x ⊆ A)
    (same : ∀ x, P.real (W.atPoint x) = μ.real (W.atPoint x)) :
    P.real A = μ.real A := by
  rw [←W.mass_sum P mA,←W.mass_sum μ mA]
  refine Finset.sum_congr rfl fun U hU => ?_
  rcases (A ∩ U).eq_empty_or_nonempty with h|⟨x,hx⟩
  · simp [h]
  rw [←W.eq_of_mem hU hx.2,inter_eq_right.mpr (stable x hx.1),same]

end CutOverlaps.Grid
