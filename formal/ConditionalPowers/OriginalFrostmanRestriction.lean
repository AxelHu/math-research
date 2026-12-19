import Mathlib.Probability.ConditionalProbability
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Tactic
noncomputable section
open MeasureTheory ProbabilityTheory Set Metric
open scoped ENNReal ProbabilityTheory
namespace ConditionalPowers.OriginalFrostmanRestriction
variable {X:Type*} [PseudoMetricSpace X] [MeasurableSpace X]
/-- Normalize only after choosing a positive patch. The strength and
power of the Frostman exponent survive unchanged; only the multiplicative
constant is paid once. A.e. output then descends to the unnormalized
restriction. -/
theorem on_patch (ν:Measure X) [IsFiniteMeasure ν] (A:Set X) (mA:MeasurableSet A)
    (c s:ℝ) (frost:∀ x r,0<r → r≤1 → ν.real (ball x r)≤c*r^s)
    (Q:X→Prop)
    (good:∀ (κ:Measure X) [IsProbabilityMeasure κ],κ Aᶜ=0 →
      (∃ C:ℝ,∀ x r,0<r → r≤1 → κ.real (ball x r)≤C*r^s) → ∀ᵐ x ∂κ,Q x):
    ∀ᵐ x ∂ν.restrict A,Q x:=by
  by_cases null:ν A=0
  · rw [Measure.restrict_eq_zero.mpr null];simp
  let κ:=cond ν A
  letI : IsProbabilityMeasure κ:=cond_isProbabilityMeasure null
  have carried:κ Aᶜ=0:=ae_iff.mp (ae_cond_mem (μ:=ν) mA)
  have cap:∃ C:ℝ,∀ x r,0<r → r≤1 → κ.real (ball x r)≤C*r^s:=by
    let h:=((ν A)⁻¹).toReal
    refine ⟨h*c,?_⟩;intro x r hr hr'
    have sub:(ν.restrict A).real (ball x r)≤ν.real (ball x r):=ENNReal.toReal_mono (measure_ne_top _ _) (Measure.restrict_le_self _)
    change (((ν A)⁻¹:ℝ≥0∞) • ν.restrict A).real (ball x r) ≤ _
    rw [measureReal_ennreal_smul_apply]
    exact (mul_le_mul_of_nonneg_left (sub.trans (frost x r hr hr')) ENNReal.toReal_nonneg).trans_eq (mul_assoc _ _ _).symm
  exact (Measure.ae_ennreal_smul_measure_iff (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _))).mp (good κ carried cap)
#print axioms on_patch
end ConditionalPowers.OriginalFrostmanRestriction
