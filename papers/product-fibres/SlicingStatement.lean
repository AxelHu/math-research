import ProductFibres

open MeasureTheory Metric Set
open scoped ENNReal NNReal

noncomputable section
namespace ProductFibres.IndependentSlicing

/-- The scalar slicing upper bound for every fixed pin, with no
measurability assumption on the source set. -/
theorem every_pin_upper {E : Type*} [MetricSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] (s : Set E) (p : E) :
    ∀ᵐ r ∂(volume : Measure ℝ), dimH {x ∈ s | dist x p=r} ≤ dimH s-1 :=
  pinned_distance_upper s p

/-- The same upper bound applies using any norm with a Lipschitz constant
relative to the fixed ambient norm. -/
theorem mixed_norm_upper {E : Type*} [NormedAddCommGroup E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] (s : Set E) (p : E) {N : E → ℝ} {C : ℝ≥0}
    (h : LipschitzWith C N) :
    ∀ᵐ r ∂(volume : Measure ℝ), dimH {x ∈ s | N (x-p)=r} ≤ dimH s-1 :=
  pinned_norm_upper s p h

#print axioms every_pin_upper
#print axioms mixed_norm_upper

end ProductFibres.IndependentSlicing
