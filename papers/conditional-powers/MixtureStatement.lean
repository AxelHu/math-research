import ConditionalPowers

open MeasureTheory Filter Metric
open scoped Topology ENNReal

namespace ConditionalPowers.MixtureTests

theorem weighted {X I : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [HasBesicovitchCovering X] [Countable I]
    (η : I→Measure X) (w : I→ℝ≥0∞) [∀ i, IsFiniteMeasure (η i)]
    [IsFiniteMeasure (Measure.sum fun i => w i • η i)] (d : ℝ)
    (hw : ∀ i, w i≠0 ∧ w i≠∞)
    (h : ∀ i, ∀ᵐ z ∂η i, Tendsto (fun r : ℝ => Real.log ((η i).real (ball z r))/Real.log r)
      (𝓝[>] 0) (𝓝 d)) :
    let ρ := Measure.sum fun i => w i • η i
    ∀ᵐ z ∂ρ, Tendsto (fun r : ℝ => Real.log (ρ.real (ball z r))/Real.log r) (𝓝[>] 0) (𝓝 d) :=
  ConditionalMixtures.exactLocal_weighted_sum η w hw h

end ConditionalPowers.MixtureTests
