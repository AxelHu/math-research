import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Covering.Vitali

/-! The limsup of a countable family with summable diameter costs has zero
Hausdorff measure. The family need not consist of measurable sets. -/

noncomputable section

namespace SliceCoarea

open Filter MeasureTheory Set TopologicalSpace Metric
open scoped Topology ENNReal

variable {X ι : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [Countable ι]
  {d : ℝ} {s : Set X}

/-- Only tail coverings are needed. They may omit any given finite subfamily. -/
theorem null_of_tail_covers (hd : 0 < d) (B : ι → Set X)
    (hs : ∑' i, ediam (B i) ^ d ≠ ∞)
    (hcov : ∀ t : Finset ι, s ⊆ ⋃ i : {i // i ∉ t}, B i) :
    μH[d] s = 0 := by
  classical
  let g (t : Finset ι) := ∑' i : {i // i ∉ t}, ediam (B i) ^ d
  have hg : Tendsto g atTop (𝓝 0) := ENNReal.tendsto_tsum_compl_atTop_zero hs
  let r (t : Finset ι) := (g t) ^ d⁻¹
  have hr : Tendsto r atTop (𝓝 0) := by
    have h := (ENNReal.continuous_rpow_const (y := d⁻¹)).continuousAt.tendsto.comp hg
    simpa only [ENNReal.zero_rpow_of_pos (inv_pos.mpr hd)] using h
  have hdiam : ∀ t : Finset ι, ∀ i : {i // i ∉ t}, ediam (B i) ≤ r t := by
    intro t i
    have hi : ediam (B i) ^ d ≤ g t := ENNReal.le_tsum
      (f := fun j : {j // j ∉ t} => ediam (B j) ^ d) i
    have h := ENNReal.rpow_le_rpow hi (inv_pos.mpr hd).le
    rw [ENNReal.rpow_rpow_inv hd.ne'] at h
    exact h
  exact bot_unique ((Measure.hausdorffMeasure_le_liminf_tsum
    (ι := fun t : Finset ι => {i // i ∉ t}) d s r hr (fun _ i => B i)
    (.of_forall hdiam) (.of_forall hcov)).trans hg.liminf_eq.le)

end SliceCoarea
