import ConditionalPowers.OriginalGraphConditionalStep
import ConditionalPowers.OriginalGraphBaseDimension
import ConditionalPowers.OriginalGraphJointLower
import Mathlib.Tactic
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Function Topology
open scoped ProbabilityTheory
namespace ConditionalPowers.OriginalGraphInductionStep
open FibreMeasure
variable {X Y U V:Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [StandardBorelSpace X] [Nonempty X] [SecondCountableTopology X] [HasBesicovitchCovering X]
  [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [StandardBorelSpace Y] [Nonempty Y] [SecondCountableTopology Y] [HasBesicovitchCovering (X×Y)]
  [MeasurableSpace U] [MeasurableSpace V] [MeasurableSpace.CountableOrCountablyGenerated X V]
/-- The actual nontrivial step of the ordered-graph argument. From the old conditionals and the single-star theorem for almost every old tuple, deduce joint absolute continuity and the sum lower bound for the true conditionals after adding the vertex. No joint-measurability assumption about exact dimension or pointwise choices of disintegrations is needed. -/
theorem append (μ:Measure X) [IsFiniteMeasure μ] (ν:Measure Y) [IsProbabilityMeasure ν] (m:Measure U) (n:Measure V) [SFinite n]
    (f:X→U) (g:X×Y→V) (mf:Measurable f) (mg:Measurable g) (a b:ℝ) (posb:0<b)
    (old:μ.map f≪m) (ed:∀ᵐ u ∂μ.map f,exactLocal (condDistrib id f μ u) a)
    (star:∀ᵐ x ∂μ,ν.map (fun y=>g (x,y))≪n ∧ ∀ᵐ v ∂ν.map (fun y=>g (x,y)),exactLocal (condDistrib id (fun y=>g (x,y)) ν v) b):
    let H:=fun z:X×Y=>(f z.1,g z)
    let π:=μ.prod ν
    π.map H≪m.prod n ∧ ∀ᵐ w ∂π.map H,∀ᵐ z ∂condDistrib id H π w,∀ c<a+b,∀ᶠ r:ℝ in 𝓝[>] 0,c<localSlope (condDistrib id H π w) z r:=by
  classical
  intro H π
  let κ:=condDistrib Prod.fst H π
  have ac:=star.mono fun _ h=>h.1
  refine ⟨OriginalGraphLawStep.append μ ν m n f g mf mg old ac,?_⟩
  obtain ⟨K,inst,condK⟩:=OriginalGraphVerticalKernel.family ν g mg
  letI:IsMarkovKernel K:=inst
  have factor:=OriginalGraphConditionalStep.factor μ ν f g mf mg K (fun x=>(condK x).1)
  have base:=OriginalGraphBaseDimension.keep μ ν n f g mf mg ac a ed
  have prof (q:ℚ) (ql:(q:ℝ)<b):∀ᵐ w ∂π.map H,∀ᵐ x ∂κ w,∀ᵐ y ∂K (x,w.2),OriginalGraphRationalProfile.Good (K (x,w.2)) y q:=by
    apply OriginalGraphConditionalStep.transport μ ν f g mf mg _ (OriginalGraphRationalProfile.lawSet K q)
    filter_upwards [star] with x hx
    filter_upwards [hx.2,(condK x).2] with v ev eq
    change ∀ᵐ y ∂K (x,v),OriginalGraphRationalProfile.Good (K (x,v)) y q
    rw [eq];exact OriginalGraphRationalProfile.of_exact _ ql ev
  have all:∀ᵐ w ∂π.map H,∀ q:ℚ,(q:ℝ)<b → ∀ᵐ x ∂κ w,∀ᵐ y ∂K (x,w.2),OriginalGraphRationalProfile.Good (K (x,w.2)) y q:=by
    apply ae_all_iff.mpr;intro q
    by_cases h:(q:ℝ)<b
    · exact (prof q h).mono fun _ hv _=>hv
    · exact ae_of_all _ (fun _ hv=>(h hv).elim)
  filter_upwards [factor,base,all] with w eq bd each
  rw [eq]
  exact OriginalGraphJointLower.from_profile (κ w) _ posb bd (fun q _ ql=>each q ql)
#print axioms append
end ConditionalPowers.OriginalGraphInductionStep
