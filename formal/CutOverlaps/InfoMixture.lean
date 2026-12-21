import CutOverlaps.CellInfo
import CutOverlaps.CrossEntropy
import Mathlib.MeasureTheory.Measure.Sub

/-! Entropy and information under finite mixtures. The
conditional information loss is at most 1 / log 2 times the mass
of the mixture, independent of all alphabet sizes. -/

noncomputable section
open MeasureTheory Set
namespace CutOverlaps.Cells

variable {Ω : Type*} [MeasurableSpace Ω] {μ ν : Measure Ω}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]

theorem entropy_local (X Y : Cells Ω)
    (le : ∀ U ∈ Y.parts, ∀ V ∈ X.parts, μ.real (U ∩ V) ≤ ν.real (U ∩ V)) :
    entropy μ univ X Y ≤ entropy ν univ X Y := by
  refine (cross_lower X Y le).trans ?_
  rw [←diagonal]
  refine Finset.sum_le_sum fun U hU => Finset.sum_le_sum fun V hV => ?_
  rcases (show 0 ≤ ν.real (U ∩ V) from measureReal_nonneg).eq_or_lt with z|p
  · have e := le_antisymm ((le U hU V hV).trans z.ge) measureReal_nonneg
    simp [e,←z]
  apply mul_le_mul_of_nonneg_right (le U hU V hV)
  exact sub_nonneg.mpr (div_le_div_of_nonneg_right
    (neg_le_neg (Real.log_le_log p (measureReal_mono inter_subset_left))) log_two_pos.le)

variable (μ ν)

theorem total (U : Set Ω) : (μ+ν).real U = μ.real U + ν.real U := by
  rw [measureReal_def,Measure.add_apply,ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
  rfl

theorem entropy_lower (X Y : Cells Ω) :
    entropy μ univ X Y + entropy ν univ X Y ≤ entropy (μ+ν) univ X Y := by
  rw [←diagonal (μ+ν),cross_add]
  apply add_le_add
  · apply cross_lower
    intro U _ V _
    rw [total]
    exact le_add_of_nonneg_right measureReal_nonneg
  · apply cross_lower
    intro U _ V _
    rw [total]
    exact le_add_of_nonneg_left measureReal_nonneg

theorem entropy_upper (X Y : Cells Ω) :
    entropy (μ+ν) univ X Y ≤ entropy μ univ X Y + entropy ν univ X Y +
      (μ+ν).real univ / Real.log 2 := by
  rw [←diagonal (μ+ν),cross_add]
  have a := cross_upper (μ := μ) (ν := μ+ν) X Y (fun _ _ _ _ => by
    rw [total]; exact le_add_of_nonneg_right measureReal_nonneg)
  have b := cross_upper (μ := ν) (ν := μ+ν) X Y (fun _ _ _ _ => by
    rw [total]; exact le_add_of_nonneg_left measureReal_nonneg)
  rw [total] at a b ⊢
  exact (add_le_add a b).trans_eq (by ring)

theorem cmi_add_measures (X Y R : Cells Ω) :
    cmi μ X Y R + cmi ν X Y R ≤ cmi (μ+ν) X Y R + (μ+ν).real univ / Real.log 2 := by
  unfold cmi
  linarith only [entropy_lower μ ν X R,entropy_upper μ ν X (R.pair Y)]

theorem cmi_under {P Q : Measure Ω} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (le : P ≤ Q) (X Y R : Cells Ω) :
    cmi P X Y R ≤ cmi Q X Y R + Q.real univ / Real.log 2 := by
  have b := cmi_add_measures (Q-P) P X Y R
  rw [Measure.sub_add_cancel_of_le le] at b
  exact (le_add_of_nonneg_left (cmi_nonneg _ _ _ _)).trans b

end CutOverlaps.Cells
