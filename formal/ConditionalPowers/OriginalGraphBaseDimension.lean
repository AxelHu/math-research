import ConditionalPowers.OriginalGraphBasePosterior
import ConditionalPowers.OriginalReweightedDimension
import Mathlib.Tactic
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
namespace ConditionalPowers.OriginalGraphBaseDimension
open FibreMeasure
variable {X Y U V:Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [StandardBorelSpace X] [Nonempty X] [SecondCountableTopology X] [HasBesicovitchCovering X]
  [MeasurableSpace Y] [MeasurableSpace U] [MeasurableSpace V]
/-- The old vertices retain their *exact* old conditional dimension after revealing the next star. Both sides are actual conditional laws. The old output need not itself have a bounded or positive density. -/
theorem keep (μ:Measure X) [IsFiniteMeasure μ] (ν:Measure Y) [IsFiniteMeasure ν] (n:Measure V) [SFinite n]
    (f:X→U) (g:X×Y→V) (mf:Measurable f) (mg:Measurable g) (star:∀ᵐ x ∂μ,ν.map (fun y=>g (x,y))≪n)
    (d:ℝ) (ed:∀ᵐ u ∂μ.map f,exactLocal (condDistrib id f μ u) d):
    let H:=fun z:X×Y=>(f z.1,g z)
    ∀ᵐ w ∂(μ.prod ν).map H,exactLocal (condDistrib Prod.fst H (μ.prod ν) w) d:=by
  intro H
  have abs: (μ.prod ν).map H≪(μ.map f).prod n:=OriginalGraphLawStep.append μ ν _ n f g mf mg Measure.AbsolutelyContinuous.rfl star
  have old:∀ᵐ w ∂(μ.prod ν).map H,exactLocal (condDistrib id f μ w.1) d:=abs.ae_le (Measure.quasiMeasurePreserving_fst.ae ed)
  filter_upwards [old,OriginalGraphBasePosterior.posterior μ ν n f g mf mg star] with w before ac
  exact OriginalReweightedDimension.exact_of_ac _ _ before ac
#print axioms keep
end ConditionalPowers.OriginalGraphBaseDimension
