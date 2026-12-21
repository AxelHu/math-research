import CutOverlaps.InfoMixture

/-! Passing conditional information from a dominating probability
law to an absolutely bounded sample. A separate statement for
conditional entropy only requires domination on the reported
finite cells. -/

noncomputable section
open MeasureTheory Set
open scoped NNReal
namespace CutOverlaps.Cells

variable {Ω : Type*} [MeasurableSpace Ω] {μ ν : Measure Ω}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]

theorem entropy_smul (μ : Measure Ω) [IsFiniteMeasure μ] (c : ℝ≥0) (X Y : Cells Ω) :
    entropy (c • μ) univ X Y = (c:ℝ) * entropy μ univ X Y := by
  rw [←diagonal,←diagonal,cross,cross,Finset.mul_sum]
  refine Finset.sum_congr rfl fun U _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun V _ => ?_
  rw [measureReal_nnreal_smul_apply,measureReal_nnreal_smul_apply]
  by_cases z : (c:ℝ) = 0
  · simp [z]
  rcases (show 0 ≤ μ.real (U ∩ V) from measureReal_nonneg).eq_or_lt with h|h
  · simp [←h]
  have a := h.trans_le (measureReal_mono inter_subset_left)
  unfold bits
  rw [Real.log_mul z h.ne',Real.log_mul z a.ne']
  ring

theorem cmi_smul (μ : Measure Ω) [IsFiniteMeasure μ] (c : ℝ≥0) (X Y R : Cells Ω) :
    cmi (c • μ) X Y R = (c:ℝ) * cmi μ X Y R := by
  rw [cmi,cmi,entropy_smul,entropy_smul,mul_sub]

theorem local_comparison (X Y : Cells Ω) {C : ℝ} (hc : 0 ≤ C)
    (le : ∀ U ∈ Y.parts, ∀ V ∈ X.parts, ν.real (U ∩ V) ≤ C * μ.real (U ∩ V)) :
    entropy ν univ X Y ≤ C * entropy μ univ X Y := by
  let c : ℝ≥0 := ⟨C,hc⟩
  change _ ≤ (c:ℝ) * entropy μ univ X Y
  rw [←entropy_smul]
  exact entropy_local X Y (fun U hU V hV => by
    rw [measureReal_nnreal_smul_apply]
    exact le U hU V hV)

def Dominates (μ ν : Measure Ω) (C : ℝ) :=
  ∀ E, MeasurableSet E → ν.real E ≤ C * μ.real E

theorem cmi_finite {C : ℝ} (hc : 0 ≤ C) (bound : Dominates μ ν C) (X Y R : Cells Ω) :
    cmi ν X Y R ≤ C * (cmi μ X Y R + μ.real univ / Real.log 2) := by
  let c : ℝ≥0 := ⟨C,hc⟩
  have le : ν ≤ c • μ := by
    refine Measure.le_iff.mpr fun E hE => ?_
    apply (ENNReal.toReal_le_toReal (measure_ne_top ν _) (measure_ne_top (c • μ) _)).mp
    change ν.real E ≤ (c • μ).real E
    rw [measureReal_nnreal_smul_apply]
    exact bound E hE
  have b := cmi_under le X Y R
  rw [cmi_smul,measureReal_nnreal_smul_apply] at b
  rw [mul_add,←mul_div_assoc]
  exact b

theorem cmi_comparison {P : Measure Ω} [IsProbabilityMeasure P] {C : ℝ} (hc : 0 ≤ C)
    (bound : Dominates P ν C) (X Y R : Cells Ω) :
    cmi ν X Y R ≤ C * (cmi P X Y R + 1 / Real.log 2) := by
  simpa only [probReal_univ] using cmi_finite hc bound X Y R

end CutOverlaps.Cells
