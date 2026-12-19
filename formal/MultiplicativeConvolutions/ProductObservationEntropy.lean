import MultiplicativeConvolutions.FiniteGridObservationEntropy
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Independent, not necessarily identically distributed finite
reports have additive Shannon entropy, including zero-probability
atoms. Applied to coordinatewise grids, this supplies the sum of the
actual original single-arm entropies before any labels are revealed. -/
noncomputable section
namespace MultiplicativeConvolutions.ProductObservationEntropy
open MeasureTheory Set Finset
open MultiplicativeConvolutions.FiniteEntropyChain
open MultiplicativeConvolutions.FiniteGridObservationEntropy
open scoped Classical
variable {I : Type*} [Fintype I] {A : I→Type*} [∀ i,Fintype (A i)]

theorem entropy_product (p : ∀ i,A i→ℝ) (h1 : ∀ i,∑ a,p i a=1) :
    entropy (fun x : ∀ i,A i=>∏ i,p i (x i))=∑ i,entropy (p i) := by
  let q (x : ∀ i,A i) := ∏ i,p i (x i)
  have he (x : ∀ i,A i) : entropyTerm (q x)=∑ i,q x*(-Real.log (p i (x i))) := by
    by_cases hq : q x=0
    · simp [hq,entropyTerm]
    · have hv : ∀ i,p i (x i)≠0 := fun i hi=>hq (Finset.prod_eq_zero (Finset.mem_univ i) hi)
      unfold entropyTerm q
      rw [Real.log_prod (fun i _=>hv i),←Finset.mul_sum,Finset.sum_neg_distrib];ring
  change (∑ x,entropyTerm (q x))=_
  simp_rw [he];rw [Finset.sum_comm]
  apply Finset.sum_congr rfl;intro i _
  let f (j : I) (a : A j) := if j=i then p j a*(-Real.log (p j a)) else p j a
  have hf (x : ∀ j,A j) : ∏ j,f j (x j)=q x*(-Real.log (p i (x i))) := by
    have hh (j) : f j (x j)=p j (x j)*(if j=i then -Real.log (p j (x j)) else 1) := by
      by_cases hj : j=i <;> simp [f,hj]
    simp_rw [hh];rw [Finset.prod_mul_distrib];simp [q]
  simp_rw [←hf]
  rw [←Fintype.prod_sum f]
  have hsum (j) : ∑ a,f j a=if j=i then entropy (p j) else 1 := by
    by_cases hj : j=i
    · simp only [f,hj,if_true,entropy,entropyTerm];apply Finset.sum_congr rfl;intro a _;ring
    · simp only [f,if_neg hj,h1]
  simp_rw [hsum];simp

theorem obsEntropy_independent {X : I→Type*} [∀ i,MeasurableSpace (X i)] [∀ i,MeasurableSpace (A i)]
    [∀ i,MeasurableSingletonClass (A i)] (μ : ∀ i,Measure (X i)) [∀ i,IsProbabilityMeasure (μ i)]
    (f : ∀ i,X i→A i) (hf : ∀ i,Measurable (f i)) :
    obsEntropy (Measure.pi μ) (fun x i=>f i (x i))=∑ i,obsEntropy (μ i) (f i) := by
  letI (i : I) : IsProbabilityMeasure ((μ i).map (f i)) := Measure.isProbabilityMeasure_map (hf i).aemeasurable
  have hmap := Measure.pi_map_pi (μ:=μ) (fun i=>(hf i).aemeasurable)
  let F (x : ∀ i,X i) (i : I) := f i (x i)
  have hF : Measurable F := measurable_pi_lambda _ fun i=>(hf i).comp (measurable_pi_apply i)
  have hw (x : ∀ i,A i) : obsWeight (Measure.pi μ) F x=∏ i,obsWeight (μ i) (f i) (x i) := by
    change ((Measure.pi μ) (F ⁻¹' {x})).toReal=_
    rw [←Measure.map_apply hF (measurableSet_singleton _),hmap,Measure.pi_singleton,ENNReal.toReal_prod]
    apply Finset.prod_congr rfl;intro i _;unfold obsWeight
    rw [Measure.map_apply (hf i) (measurableSet_singleton _)]
  unfold obsEntropy
  change entropy (obsWeight (Measure.pi μ) F)=_
  rw [funext hw]
  exact entropy_product (fun i=>obsWeight (μ i) (f i)) (fun i=>obsWeight_sum (μ i) (f i) (hf i))
end MultiplicativeConvolutions.ProductObservationEntropy
