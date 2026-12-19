import MultiplicativeConvolutions.FiniteGridObservationEntropy
import Mathlib.Probability.Kernel.MeasurableLIntegral
import Mathlib.Probability.Kernel.Composition.MapComap
import Mathlib.MeasureTheory.Integral.Prod

/-! Actual conditional grid entropy as a joint measurable function of
the observation parameter and revealed calendar. The construction uses
the full conditional probability kernel, not a finite calendar proxy. -/
noncomputable section
namespace MultiplicativeConvolutions.ConditionalGridEntropy

open MeasureTheory ProbabilityTheory Set
open MultiplicativeConvolutions.FiniteEntropyChain
open MultiplicativeConvolutions.FiniteGridObservationEntropy
open scoped Classical ENNReal BigOperators
variable {Ω X Θ A : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Θ]
  [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]

def conditionalGridEntropy (κ : Kernel Ω X) (label : Θ×X→A) (θ : Θ) (ω : Ω) : ℝ :=
  obsEntropy (κ ω) (fun x=>label (θ,x))

omit [Fintype A] in
theorem measurable_conditional_obsWeight (κ : Kernel Ω X) [IsMarkovKernel κ] (label : Θ×X→A)
    (hL : Measurable label) (a : A) :
    Measurable (fun z : Θ×Ω=>obsWeight (κ z.2) (fun x=>label (z.1,x)) a) := by
  let η := Kernel.comap κ Prod.snd (measurable_snd : Measurable (Prod.snd : Θ×Ω→Ω))
  have hEl (z : Θ×Ω) : obsWeight (κ z.2) (fun x=>label (z.1,x)) a=
      (∫⁻ x,if label (z.1,x)=a then (1:ℝ≥0∞) else 0 ∂η z).toReal := by
    rw [Kernel.comap_apply]
    exact obsWeight_eq_lintegral _ _ (hL.comp (measurable_const.prodMk measurable_id)) a
  simp_rw [hEl]
  apply ENNReal.measurable_toReal.comp
  have he : Measurable (fun q : (Θ×Ω)×X=>label (q.1.1,q.2)) :=
    hL.comp (measurable_fst.fst.prodMk measurable_snd)
  have hI : Measurable (fun q : (Θ×Ω)×X=>if label (q.1.1,q.2)=a then (1:ℝ≥0∞) else 0) :=
    Measurable.ite (he (measurableSet_singleton a)) measurable_const measurable_const
  exact Measurable.lintegral_kernel_prod_right' (κ:=η) hI

theorem measurable_conditionalGridEntropy (κ : Kernel Ω X) [IsMarkovKernel κ]
    (label : Θ×X→A) (hL : Measurable label) :
    Measurable (fun q : Θ×Ω=>conditionalGridEntropy κ label q.1 q.2) := by
  unfold conditionalGridEntropy obsEntropy entropy
  apply Finset.measurable_sum
  intro a _
  exact Real.continuous_negMulLog.measurable.comp
    (measurable_conditional_obsWeight κ label hL a)

theorem measurable_mean_conditionalGridEntropy (κ : Kernel Ω X) [IsMarkovKernel κ]
    (ν : Measure Ω) [SFinite ν] (label : Θ×X→A) (hL : Measurable label) :
    Measurable (fun θ=>∫ ω,conditionalGridEntropy κ label θ ω ∂ν) :=
  (measurable_conditionalGridEntropy κ label hL).stronglyMeasurable.integral_prod_right'.measurable

end MultiplicativeConvolutions.ConditionalGridEntropy
