import ConformalFibres.Posterior
import Mathlib.Probability.Kernel.CondDistrib

/-! Application to the regular conditional probability in Mathlib. -/

noncomputable section

namespace ConformalFibres

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped Topology ENNReal

open ProbabilityTheory

variable {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
  [MeasurableSpace Y] {F : X → Y}

theorem condDistrib_open (σ : Measure X) [IsFiniteMeasure σ]
    (hF : Measurable F) :
    OpenPosterior σ F (condDistrib id F σ) := by
  constructor
  · exact fun U hU => Kernel.measurable_coe _ hU.measurableSet
  · intro U hU
    ext A hA
    rw [Measure.map_apply hF hA, Measure.restrict_apply (hF hA),
      withDensity_apply _ hA, Measure.restrict_map hF hA,
      lintegral_map (Kernel.measurable_coe _ hU.measurableSet) hF]
    exact (setLIntegral_preimage_condDistrib (μ := σ) hF
      aemeasurable_id hU.measurableSet hA).symm

variable {Ω : Type*} [MeasurableSpace Ω] [SecondCountableTopology X] [MetricSpace Y]
  [BorelSpace Y] [SecondCountableTopology Y] [HasBesicovitchCovering Y]
  {P : Measure Ω} [IsFiniteMeasure P] {π : Ω → X} {R : Set X} {m : Measure Y}
  [IsLocallyFiniteMeasure m]

/-- No choice of a disintegration or extra posterior hypothesis is needed. -/
theorem regular_condDistrib_support (d : RegularCoding P π F R m) :
    ∀ᵐ y ∂(P.map π).map F,
      (condDistrib id F (P.map π) y).support = closure (R ∩ F ⁻¹' {y}) :=
  ae_conditional_support d (condDistrib_open _ d.measurableObservation)

/-- In the everywhere regular case the conditional support is the complete
geometric fibre for almost every output. -/
theorem full_condDistrib_support (d : RegularCoding P π F univ m)
    (hF : Continuous F) :
    ∀ᵐ y ∂(P.map π).map F,
      (condDistrib id F (P.map π) y).support = F ⁻¹' {y} :=
  ae_conditional_support_full d (condDistrib_open _ d.measurableObservation) hF

end ConformalFibres
