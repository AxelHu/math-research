import ConditionalPowers.PhysicalSimilarityCriterion
import Mathlib.Tactic
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace ConditionalPowers.StoppedProductMixture
open OrdinaryStop TransferStops BernoulliPrepend BernoulliBands PhysicalSimilarityCriterion RawCylinderBand
variable {I : Type*} [Fintype I] [DecidableEq I] {A : I→Type*}
  [∀ i,Fintype (A i)] [∀ i,MeasurableSpace (A i)] [∀ i,MeasurableSingletonClass (A i)]
  {T : I→Type*} [∀ i,MeasurableSpace (T i)]

theorem observed (p : ∀ i,Measure (A i)) [∀ i,IsProbabilityMeasure (p i)]
    (S : ∀ i,A i→T i→T i) (hS : ∀ i a,Measurable (S i a))
    (code : ∀ i,(ℕ→A i)→T i) (hE : ∀ i,Measurable (code i))
    (rec : ∀ i x,code i x=S i (x 0) (code i (fun j=>x (j+1))))
    (d : ∀ i,A i→ℝ) (s : I→ℝ) (N : I→ℕ) (hN : ∀ i x,s i≤elapsed (d i) x (N i))
    (pad : ∀ i,A i) {V : Type*} [MeasurableSpace V] (f : (∀ i,T i)→V) (hf : Measurable f) :
    let E := fun x : Addr A=>fun i=>code i (x i)
    let μ := addressLaw p
    let ξ := μ.map E
    let W := read d s N hN pad
    ξ.map f = ∑ w : Words A N,μ (W ⁻¹' {w}) • ξ.map (f ∘ gword S N pad w) := by
  classical
  intro E μ ξ W
  let F := f ∘ E
  have hm : Measurable E := measurable_pi_lambda _ fun i=>(hE i).comp (measurable_pi_apply i)
  have hF := hf.comp hm
  have hw : Measurable W := measurable_read d s N hN pad
  have htotal : μ.map F = ∑ w : Words A N, restrictedObs μ F W w := by
    simpa [restrictedObs] using refine_law μ F hF (fun _=>()) W hw (fun _=>()) (fun _=>rfl) ()
  change (μ.map E).map f=_
  rw [Measure.map_map hf hm,show f ∘ E=F from rfl,htotal]
  apply Finset.sum_congr rfl
  intro w _
  by_cases h : (W ⁻¹' {w}).Nonempty
  · obtain ⟨z,hz⟩ := h
    have he : W z=w := hz
    rw [←he]
    have hmap : wordMap N pad (W z) = prepend (fun i=>(W z i).1.val) z := by
      funext x i j
      by_cases hj : j<cutIndex (d i) (s i) (N i) (hN i) (z i)
      · have hNj := hj.trans_le (cutIndex_le (d i) (s i) (N i) (hN i) (z i))
        simp [W,wordMap,prepend,TransferStops.read,stoppedWord,complete,hj,hNj]
      · simp [W,wordMap,prepend,TransferStops.read,stoppedWord,hj]
    rw [restrictedObs,stopped_law p d s N hN pad z,Measure.map_smul,
      Measure.map_map hF (measurable_prepend _ _),←hmap]
    congr 1
    exact actual_word p S hS code hE rec f hf N pad _
  · have hz : W ⁻¹' {w} = ∅ := not_nonempty_iff_eq_empty.mp h
    simp [restrictedObs,hz]

#print axioms observed
end ConditionalPowers.StoppedProductMixture
