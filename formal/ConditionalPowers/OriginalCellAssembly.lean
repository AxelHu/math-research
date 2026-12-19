import ConditionalPowers.OriginalActiveWeights
import ConditionalPowers.OriginalActiveBall
import ConditionalPowers.ActualBlockUpdate
import Mathlib.Tactic
noncomputable section
open Set Finset MeasureTheory Real Metric
open scoped Classical ENNReal
namespace ConditionalPowers.OriginalCellAssembly
open OriginalActiveWeights NormalizedCopies PowerExpansion DyadicEnergy StoppedCellWeights StoppedActiveCells
variable {X U C V:Type*} [MeasurableSpace X] [Fintype U] [MeasurableSpace U] [MeasurableSingletonClass U]
  [DecidableEq C] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V] [BorelSpace V]
/-- Reassemble the actual stopping weights on the active subtype. The
model's source-event estimate is invoked only at an original positive
cell; in the zero-cell case the tuple event is empty. -/
theorem assemble (μ:Measure X) [IsProbabilityMeasure μ] (T:X→U) (hT:Measurable T) (lab:U→C)
    (bad:Finset U) (Z:U→V) (c:C) (q:ℕ) (hq:0<q) (r K:ℝ) (hr:0≤r) (hK:0≤K)
    (good:X→Prop) (hgood:∀ x,T x∉bad → good x) (h:U→ℝ)
    (hout:∀ u∈bad,h u=0) (hin:∀ u∉bad,h u=μ.real (T ⁻¹' {u})):
    let p:=fun u=>μ.real (T ⁻¹' {u})
    let S:=active lab h c
    let B:={x|lab (T x)=c}
    let ν:=ProbabilityTheory.cond μ B
    (μ B≠0 → ∀ (E:Finset (Fin q→U)) (y:V),
      (∀ w∈E,(∏ j,ν.real (T ⁻¹' {w j}))≠0 → dist y (normalizedPosition (fun _=>Z) w)≤r) →
      (∀ w∈E,(∏ j,ν.real (T ⁻¹' {w j}))≠0 → ∀ j,∃ x,T x=w j ∧ lab (T x)=c ∧ good x) →
      (∑ w∈E,∏ j,ν.real (T ⁻¹' {w j}))≤K) →
    ∀ y:V,atomic (fun w:Fin q→S=>ENNReal.ofReal (powerWeight (fun i:S=>kept lab p h c i.val) w))
      (powerPosition (fun i:S=>Z i.val)) (closedBall y r)≤ENNReal.ofReal K := by
  classical
  have eh:h=(fun u=>if u∈bad then 0 else μ.real (T ⁻¹' {u})):=by
    funext u;by_cases hu:u∈bad
    · simpa only [if_pos hu] using hout u hu
    · simpa only [if_neg hu] using hin u hu
  subst h
  intro p S B ν H y
  let h:=fun u=>if u∈bad then 0 else p u
  have A:=conditional μ T hT lab c bad
  obtain ⟨E,hE,eq⟩:=OriginalActiveBall.event S (fun u=>ν.real (T ⁻¹' {u})) (fun _=>measureReal_nonneg) Z q hq r hr y
  have hp: (fun i:S=>kept lab p h c i.val)=(fun i:S=>ν.real (T ⁻¹' {i.val})):=funext (fun i=>(A i).2.2.symm)
  rw [hp,eq];apply ENNReal.ofReal_le_ofReal
  by_cases hB:μ B≠0
  · apply H hB E ((sqrt (q:ℝ))⁻¹ • y)
    · exact fun w hw _=>(hE w hw).2
    · intro w hw hm j
      have hmass:ν.real (T ⁻¹' {w j})≠0:=fun hz=>hm (prod_eq_zero (mem_univ j) hz)
      obtain ⟨x,hx,ex⟩:=ActualBlockUpdate.terminal_witness μ B (cell_meas T hT lab c) T (w j) hmass
      have hs:w j∈S:=(hE w hw).1 j
      exact ⟨x,ex,hx,hgood x (ex ▸ (A ⟨w j,hs⟩).2.1)⟩
  · have hn:E=∅:=eq_empty_iff_forall_notMem.mpr (fun w hw=>hB ((A ⟨w ⟨0,hq⟩,(hE w hw).1 _⟩).1))
    simpa [hn] using hK
#print axioms assemble
end ConditionalPowers.OriginalCellAssembly
