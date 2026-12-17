import GaussianPins.Open
import Mathlib.MeasureTheory.Measure.Regular

/-!
# Equal weights are normalized Hausdorff measure
-/
noncomputable section
open Metric MeasureTheory Measure Set
open scoped NNReal ENNReal
namespace GaussianPins.System
variable {m : ℕ} [NeZero m] (S : System m)

omit [NeZero m] in
lemma positive_mass {a : ℝ≥0} (ha : 0 < a) (hm : S.N ^ (a:ℝ) = m)
    {g : ℝ} (hg : S.Spaced g) (hk : 1 < m) :
    0 < hausdorffMeasure (a:ℝ) S.attractor := by
  obtain ⟨f,B,hH,hs⟩ := S.holder_reading hg ha hm hk
  have h := (measure_mono hs).trans (hH.hausdorffMeasure_image_le ha (d := 1) (by norm_num))
  rw [hausdorffMeasure_real,Real.volume_Icc,sub_zero,mul_one] at h
  by_contra! e
  rw [nonpos_iff_eq_zero.mp e] at h
  simp at h

theorem normalized {a : ℝ} (ha : 0 < a) (hm : S.N ^ a = m) :
    (hausdorffMeasure a).restrict S.attractor =
      hausdorffMeasure a S.attractor • S.natural := by
  let c := hausdorffMeasure a S.attractor
  let ν := c • S.natural
  have hc : c < ∞ := lt_top_iff_ne_top.mpr (S.finite_measure ha hm)
  haveI : IsFiniteMeasure ((hausdorffMeasure a).restrict S.attractor) :=
    ⟨by rw [Measure.restrict_apply MeasurableSet.univ,univ_inter]; exact hc⟩
  haveI : IsFiniteMeasure ν := ⟨by simpa [ν,smul_apply] using hc⟩
  apply Measure.eq_of_le_of_measure_univ_eq
  · rw [Measure.le_iff]
    intro A hA
    rw [Measure.restrict_apply hA]
    by_contra! e
    obtain ⟨U,hu,ho,hc'⟩ := A.exists_isOpen_lt_of_lt (μ := ν) _ e
    have hl := (measure_mono (Set.inter_subset_inter_left S.attractor hu)).trans
      (S.mass_le_open ha hm ho)
    exact (not_le.mpr hc') hl
  · simp

end GaussianPins.System
