import SliceCoarea.Recurrence
import Mathlib.MeasureTheory.Covering.Besicovitch

/-! From the fibre kernel to the differentiation estimates on source cells. -/

noncomputable section

namespace SliceCoarea

open Filter MeasureTheory Set TopologicalSpace Metric
open scoped Topology ENNReal

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {P : Measure X} {ν : Measure Y} {F : X → Y} {m : Y → Measure X}

theorem FibreLaw.integral_on (L : FibreLaw P ν F m) {C : Set X} (hC : MeasurableSet C)
    {V : Set Y} (hV : MeasurableSet V) :
    P (C ∩ F ⁻¹' V) = ∫⁻ y in V, m y C ∂ν := by
  rw [L.integral _ (hC.inter (L.map_meas hV)), ← lintegral_indicator hV]
  apply lintegral_congr_ae
  filter_upwards [L.support] with y hy
  by_cases h : y ∈ V
  · rw [Set.indicator_of_mem h]
    apply measure_congr
    filter_upwards [hy] with x hx
    change (x ∈ C ∧ F x ∈ V) = (x ∈ C)
    simp [hx, h]
  · rw [Set.indicator_of_notMem h, ← measure_empty (μ := m y)]
    apply measure_congr
    filter_upwards [hy] with x hx
    change (x ∈ C ∧ F x ∈ V) = (x ∈ (∅ : Set X))
    simp [hx, h]

variable [IsFiniteMeasure P] [MetricSpace Y] [BorelSpace Y]
  [SecondCountableTopology Y] [HasBesicovitchCovering Y]
  [IsLocallyFiniteMeasure ν] [SFinite ν]

theorem FibreLaw.ae_volume_ratio (L : FibreLaw P ν F m)
    {C : Set X} (hC : MeasurableSet C) {r : ℕ → ℝ}
    (hr : Tendsto r atTop (𝓝[>] 0)) :
    ∀ᵐ y ∂ν, Tendsto (fun n => P (C ∩ F ⁻¹' closedBall y (r n)) /
        ν (closedBall y (r n))) atTop (𝓝 (m y C)) := by
  have hfin : (∫⁻ y, m y C ∂ν) ≠ ∞ := by
    rw [← L.integral C hC]
    exact measure_ne_top P C
  have h := VitaliFamily.ae_tendsto_lintegral_div' (Besicovitch.vitaliFamily ν)
    (L.kernel C hC) hfin
  filter_upwards [h] with y hy
  simp_rw [L.integral_on hC measurableSet_closedBall]
  exact hy.comp ((Besicovitch.tendsto_filterAt ν y).comp hr)

end SliceCoarea
