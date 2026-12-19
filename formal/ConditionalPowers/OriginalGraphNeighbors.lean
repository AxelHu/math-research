import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic
noncomputable section
open MeasureTheory Set Function
namespace ConditionalPowers.OriginalGraphNeighbors
variable {E I J:Type*} [MeasurableSpace E] [Fintype I] [Fintype J]
/-- Sampling distinct earlier vertices from an independent joint law gives precisely the product of their ORIGINAL marginal laws, not an independence assumption on previously observed graph outputs. -/
theorem select (μ:I→Measure E) [∀ i,IsProbabilityMeasure (μ i)] (j:J↪I):
    MeasurePreserving (fun x:I→E=>x ∘ j) (Measure.pi μ) (Measure.pi (fun i=>μ (j i))):=by
  classical
  let p:=Set.range j
  letI:Fintype p:=Subtype.fintype (fun i=>i∈p)
  let b:J≃p:=Equiv.ofInjective j j.injective
  let e:=MeasurableEquiv.piCongrLeft (fun _:p=>E) b
  have first:=measurePreserving_piEquivPiSubtypeProd μ (fun i=>i∈p)
  have snd:MeasurePreserving Prod.fst ((Measure.pi (fun i:p=>μ i)).prod (Measure.pi (fun i:{i//i∉p}=>μ i))) (Measure.pi (fun i:p=>μ i)):=by
    exact ⟨measurable_fst,by simp⟩
  have last:= (measurePreserving_piCongrLeft (fun i:p=>μ i) b).symm
  have h:=last.comp (snd.comp first)
  exact h
/-- Begin with genuinely independent choices of fixed pins AND free old vertices. The selected neighbor test then holds at almost every pin tuple and, for each of these, almost every free tuple. No measurability of the final exact-dimension predicate is required. -/
theorem pin_fubini {A B:Type*} [Fintype A] [Fintype B] (m:A⊕B→Measure E) [∀ i,IsProbabilityMeasure (m i)]
    (j:J↪A⊕B) (p:(J→E)→Prop) (h:∀ᵐ u ∂Measure.pi (fun i=>m (j i)),p u):
    ∀ᵐ pin ∂Measure.pi (fun i:A=>m (.inl i)),∀ᵐ old ∂Measure.pi (fun i:B=>m (.inr i)),p ((Sum.elim pin old) ∘ j):=by
  have a:∀ᵐ v ∂Measure.pi m,p (v ∘ j):=(select m j).quasiMeasurePreserving.ae h
  exact Measure.ae_ae_of_ae_prod ((measurePreserving_sumPiEquivProdPi_symm m).quasiMeasurePreserving.ae a)
#print axioms select
#print axioms pin_fubini
end ConditionalPowers.OriginalGraphNeighbors
