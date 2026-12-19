import ConditionalPowers.WindowLayer
import ConditionalPowers.LocalCriterion
import Mathlib.Tactic
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal
namespace ConditionalPowers.OriginalWindowAverage
open WindowLayer TubeGridLabels
/-- Integrate the minimum over the actual finite list of stops, against
the original parameter law, not the sum of separately normalized pieces.
Neither the number of parameters cells nor the number of source cylinders
appears in the cost. -/
theorem mean {b L:ℕ} [Nonempty (Fin L)] (μ:Measure (E b)) (a:ℕ→Layer b) (B:Set (E b))
    (hdec:μ=(∑ i∈Finset.range L,total (a i))+μ.restrict B)
    (cost:Fin L→E b→ℝ≥0∞) (M D:ℝ≥0∞) (hM:∀ i x,cost i x≤M)
    (hc:∀ i:Fin L,∀ j∈(a i).keys,(∫⁻ x,cost i x ∂(a i).law j)≤D):
    (∫⁻ x,⨅ i,cost i x ∂μ)≤(∑ i∈Finset.range L,weight (a i))*D+M*μ B := by
  let f:=fun x:E b=>⨅ i,cost i x
  have layer (i:ℕ) (hi:i<L):(∫⁻ x,f x ∂total (a i))≤weight (a i)*D:=by
    dsimp only [total,weight]
    rw [lintegral_finset_sum_measure,Finset.sum_mul]
    apply Finset.sum_le_sum;intro j hj
    rw [lintegral_smul_measure,smul_eq_mul]
    apply mul_le_mul_right _ _
    exact (lintegral_mono fun x=>iInf_le (fun i=>cost i x) ⟨i,hi⟩).trans (hc ⟨i,hi⟩ j hj)
  calc
    _=(∫⁻ x,f x ∂(∑ i∈Finset.range L,total (a i)))+∫⁻ x,f x ∂μ.restrict B:=by
      rw [←lintegral_add_measure,←hdec]
    _≤_:=by
      apply add_le_add
      · rw [lintegral_finset_sum_measure,Finset.sum_mul]
        exact Finset.sum_le_sum fun i hi=>layer i (Finset.mem_range.mp hi)
      · exact (lintegral_mono fun x=>(iInf_le (fun i=>cost i x) (Classical.arbitrary _)).trans (hM _ x)).trans_eq (by rw [lintegral_const,Measure.restrict_apply_univ])
/-- A source-word estimate is charged against the true mass once,
before taking the minimum over admissible windows. -/
theorem source_average {X W:Type*} [MeasurableSpace X] (law:Measure X) (s:Finset W) (mass:W→ℝ≥0∞)
    (V:W→X→ℝ≥0∞) (K:ℝ≥0∞) (h:∀ w∈s,AEMeasurable (V w) law)
    (cap:∀ w∈s,mass w≠0 → (∫⁻ x,V w x ∂law)≤K) (hw:∑ w∈s,mass w≤1):
    (∫⁻ x,∑ w∈s,mass w*V w x ∂law)≤K:=by
  rw [lintegral_finset_sum' _ (fun w hw=>(h w hw).const_mul _)]
  calc
    _ ≤ ∑ w∈s,mass w*K:=by
      apply Finset.sum_le_sum;intro w hw
      by_cases he:mass w=0
      · simp [he]
      · rw [lintegral_const_mul'' _ (h w hw)];exact mul_le_mul_right (cap w hw he) _
    _ = (∑ w∈s,mass w)*K:=by rw [Finset.sum_mul]
    _ ≤ 1*K:=mul_le_mul_left hw _
    _ = _:=one_mul _
#print axioms mean
#print axioms source_average
end ConditionalPowers.OriginalWindowAverage
