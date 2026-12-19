import ConditionalPowers.FreshTransitionRow
import ConditionalPowers.DelayedChildGeometry
import Mathlib.Tactic
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace ConditionalPowers.ActualPastLaw
open OrdinaryStop TransferStops BernoulliPrepend ClockComposition FreshTransitionRow
variable {I:Type*} [Fintype I] [DecidableEq I] {A:I→Type*}
  [∀ i,Fintype (A i)] [∀ i,MeasurableSpace (A i)] [∀ i,MeasurableSingletonClass (A i)]
def tail (k:I→ℕ) (x:Addr A) : Addr A:=fun i=>drop (x i) (k i)
omit [Fintype I] [DecidableEq I] [∀ i,Fintype (A i)] [∀ i,MeasurableSingletonClass (A i)] in
theorem measurable_tail (k:I→ℕ) : Measurable (tail (A:=A) k) :=
  measurable_pi_lambda _ fun i=>measurable_pi_lambda _ fun j=>(measurable_pi_apply (k i+j)).comp (measurable_pi_apply i)
omit [Fintype I] [DecidableEq I] [∀ i,Fintype (A i)] [∀ i,MeasurableSingletonClass (A i)] [∀ i,MeasurableSpace (A i)] in
theorem tail_prepend (k:I→ℕ) (z x:Addr A) : tail k (prepend k z x)=x := by
  funext i j
  change (if k i+j<k i then _ else x i (k i+j-k i))=x i j
  simp

/-- Probabilities of events tested on the shifted fresh address after a
positive ordinary past are the genuine conditional probabilities with
their original denominator, without a stationarity assumption. -/
theorem conditional (p:∀ i,Measure (A i)) [∀ i,IsProbabilityMeasure (p i)]
    (d:∀ i,A i→ℝ) (s:I→ℝ) (N:I→ℕ) (hN:∀ i x,s i≤elapsed (d i) x (N i))
    (pad:∀ i,A i) (z:Addr A) :
    let μ:=addressLaw p
    let W:=read d s N hN pad
    let C:=W ⁻¹' {W z}
    let k:=fun i=>(W z i).1.val
    0<μ.real C → ∀ E:Set (Addr A),MeasurableSet E →
      (ProbabilityTheory.cond μ C).real (tail k ⁻¹' E)=μ.real E := by
  intro μ W C k hc E hE
  let U:=tail k ⁻¹' E
  have hU:MeasurableSet U:=measurable_tail k hE
  have h:=FreshTransitionRow.test p d s N hN pad z U hU hc
  have hset: prepend k z ⁻¹' U=E := by ext x;simp only [U,preimage_preimage,mem_preimage,tail_prepend]
  change μ.real (U∩C)/μ.real C=μ.real (prepend k z ⁻¹' U) at h
  rw [hset] at h
  change ((ProbabilityTheory.cond μ C) U).toReal=_
  rw [ProbabilityTheory.cond_apply' hU,ENNReal.toReal_mul,ENNReal.toReal_inv,inter_comm C U,mul_comm]
  exact h
#print axioms conditional
end ConditionalPowers.ActualPastLaw
