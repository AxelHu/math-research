import ConditionalPowers.OriginalOrthogonalReadout
import ConditionalPowers.OriginalConditionalCoordinate
import ConditionalPowers.OriginalRegularCoordinate
import ConditionalPowers.FibreMeasure
import Mathlib.Tactic
noncomputable section
open Set Function MeasureTheory ProbabilityTheory
namespace ConditionalPowers.OriginalOrthogonalLaw
open PhysicalBandDensity FibreMeasure
variable {X Z Y S:Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [StandardBorelSpace X] [Nonempty X]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z] [MeasurableSpace Z] [BorelSpace Z] [StandardBorelSpace Z]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y] [MeasurableSpace S]
omit [BorelSpace X] [FiniteDimensional ℝ Z] in
/-- Pass from an ordinary chart to the orthogonal projection named in
the manuscript: it is the same indexed family of cylinder laws, not a
new set of arbitrary density pieces. The two conditional dimensions
are preserved for the true projected law. -/
theorem plane {U:Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U] [mU:MeasurableSpace U] [bU:BorelSpace U] {ι:Type*} [Countable ι] (ν:Measure X) [IsFiniteMeasure ν] (G:X→Z) (mg:Measurable G)
    (Q:Z→L[ℝ]Y) (orth:Z→L[ℝ]U) (L:U≃L[ℝ]Y) (eq:Q=L.toContinuousLinearMap.comp orth) (A:S→Z) (ma:Measurable A) (w:ι→Measure S) (d s:ℝ):
    let ρ:=ν.map G
    ρ.map Q=Measure.sum (fun i=>(w i).map (Q∘A)) → (∀ i,Regular ((w i).map (Q∘A))) →
    (∀ᵐ y ∂ρ.map Q,exactLocal (condDistrib id Q ρ y) d ∧ exactLocal (condDistrib id (Q∘G) ν y) s) →
    ρ.map orth=Measure.sum (fun i=>(w i).map (orth∘A)) ∧ (∀ i,Regular ((w i).map (orth∘A))) ∧
    ∀ᵐ u ∂ρ.map orth,exactLocal (condDistrib id orth ρ u) d ∧ exactLocal (condDistrib id (orth∘G) ν u) s:=by
  intro ρ pieces reg ed
  have eq':(fun z=>L.symm (Q z))=orth:=by funext z;have h:=DFunLike.congr_fun eq z;change L.symm (Q z)=orth z;rw [h];exact L.symm_apply_apply _
  let e:=L.symm.toHomeomorph.toMeasurableEquiv
  have first:((ρ.map Q).map e)=ρ.map orth:=by rw [Measure.map_map e.measurable Q.continuous.measurable];exact congrArg (fun f=>ρ.map f) eq'
  have re (i:ι):(((w i).map (Q∘A)).map e)=(w i).map (orth∘A):=by
    rw [Measure.map_map e.measurable (Q.continuous.measurable.comp ma)]
    exact congrArg (fun f=>(w i).map f) (funext (fun x=>congrFun eq' (A x)))
  refine ⟨?_,fun i=>(re i) ▸ OriginalRegularCoordinate.linear L.symm _ (reg i),?_⟩
  · rw [←first,pieces,Measure.map_sum e.measurable.aemeasurable];exact congrArg Measure.sum (funext re)
  · have h₁:=OriginalConditionalCoordinate.property ρ id measurable_id Q Q.continuous.measurable e (fun η=>exactLocal η d) (ed.mono (fun _ h=>h.1))
    have map:ν.map (Q∘G)=ρ.map Q:=(Measure.map_map Q.continuous.measurable mg).symm
    have h₂:=OriginalConditionalCoordinate.property ν id measurable_id (Q∘G) (Q.continuous.measurable.comp mg) e (fun η=>exactLocal η s) (map ▸ ed.mono (fun _ h=>h.2))
    have e₁:(e ∘ Q)=orth:=eq'
    have e₂:(e ∘ (Q∘G))=orth∘G:=funext (fun x=>congrFun eq' (G x))
    rw [e₁] at h₁;rw [e₂,←Measure.map_map orth.continuous.measurable mg] at h₂
    exact h₁.and h₂
#print axioms plane
end ConditionalPowers.OriginalOrthogonalLaw
