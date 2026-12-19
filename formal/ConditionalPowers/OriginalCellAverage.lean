import ConditionalPowers.ActualWitnessMiss
import Mathlib.Probability.ConditionalProbability
import Mathlib.Tactic
noncomputable section
open MeasureTheory Set Real Finset
open scoped Classical ENNReal
namespace ConditionalPowers.OriginalCellAverage
variable {X C:Type*} [MeasurableSpace X] [Fintype C] [MeasurableSpace C] [MeasurableSingletonClass C]
/-- Average an exceptional event from the probability *before deletion*,
conditioned on the actual terminal cell. This is not a union bound over
cells: there is no dependence on their number or minimum probability. -/
theorem own_cell (μ:Measure X) [IsProbabilityMeasure μ] (cell:X→C) (hm:Measurable cell)
    (E:C→Set X) (δ:ℝ)
    (h:∀ c,0<μ.real (cell ⁻¹' {c}) → (ProbabilityTheory.cond μ (cell ⁻¹' {c})).real (E c)≤δ) :
    μ.real {x|x∈E (cell x)}≤δ := by
  let P:=fun c:C=>cell ⁻¹' {c}
  have hp (c:C):MeasurableSet (P c):=hm (measurableSet_singleton _)
  have he:{x|x∈E (cell x)}=⋃ c∈Finset.univ,(P c∩E c) := by
    ext x;simp [P]
  have hc (c:C):μ.real (P c∩E c)≤μ.real (P c)*δ := by
    have hq:=congrArg ENNReal.toReal (ProbabilityTheory.cond_mul_eq_inter (hp c) (E c) μ)
    rw [ENNReal.toReal_mul] at hq
    change (ProbabilityTheory.cond μ (P c)).real (E c)*μ.real (P c)=μ.real (P c∩E c) at hq
    rw [←hq,mul_comm]
    by_cases hn:0<μ.real (P c)
    · exact mul_le_mul_of_nonneg_left (h c hn) measureReal_nonneg
    · simp [le_antisymm (not_lt.mp hn) measureReal_nonneg]
  have ht: (∑ c,μ.real (P c))=1 := by
    simpa only [P,Finset.coe_univ,Set.preimage_univ,probReal_univ] using sum_measureReal_preimage_singleton (μ:=μ) (f:=cell) univ (fun _ _=>hm (measurableSet_singleton _))
  rw [he]
  exact (measureReal_biUnion_finset_le univ _).trans ((sum_le_sum (fun c _=>hc c)).trans_eq (by rw [←sum_mul,ht,one_mul]))
#print axioms own_cell
end ConditionalPowers.OriginalCellAverage
