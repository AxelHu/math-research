import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Real

/-! An event with uniformly small sections outside a small calendar
exception has small probability in the independent product. -/
noncomputable section
namespace MultiplicativeConvolutions.ProbabilityBadSlices
open Set MeasureTheory MeasureTheory.Measure
open scoped ENNReal

theorem product_probability_bad_slices {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (ν : Measure X) (μ : Measure Y) [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    {A : Set (X×Y)} (hA : MeasurableSet A) {B : Set X} (hB : MeasurableSet B)
    {d : ℝ} (hd : 0≤d) (hSlice : ∀ x∉B, μ.real (Prod.mk x ⁻¹' A)≤d) :
    (ν.prod μ).real A≤ν.real B+d := by
  classical
  have hPoint (x : X) : μ (Prod.mk x ⁻¹' A)≤ENNReal.ofReal d+B.indicator (fun _=>1) x := by
    by_cases hx : x∈B
    · simp only [Set.indicator_of_mem hx]
      calc
        _ ≤ μ Set.univ := measure_mono (Set.subset_univ _)
        _ = 1 := measure_univ
        _ ≤ _ := le_add_of_nonneg_left bot_le
    · simp only [Set.indicator_of_notMem hx,add_zero]
      exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hd).mpr (hSlice x hx)
  have H : ν.prod μ A≤ENNReal.ofReal d+ν B := by
    rw [Measure.prod_apply hA]
    refine (lintegral_mono hPoint).trans_eq ?_
    rw [lintegral_add_left measurable_const,lintegral_indicator hB]
    simp
  rw [measureReal_def,measureReal_def]
  have H' := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,measure_ne_top _ _⟩) H
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top (measure_ne_top _ _),ENNReal.toReal_ofReal hd] at H'
  exact H'.trans_eq (add_comm _ _)

end MultiplicativeConvolutions.ProbabilityBadSlices
