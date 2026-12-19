import ConditionalPowers.WholePrefixDeletion
import Mathlib.Tactic
noncomputable section
open MeasureTheory Set Finset
open scoped Classical
namespace ConditionalPowers.WholeChildSelection
variable {X V : Type*} [MeasurableSpace X] [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]

/-- Round a common positive restriction to a deletion of whole atoms.
Charge rejected atoms to lost mass and surviving atoms to the common
restriction. Neither the rounding nor its loss depends on any ball test. -/
theorem select (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure X) [IsFiniteMeasure ν]
    (hν : ν≤μ) (W:X→V) (hW:Measurable W) :
    ∃ bad : Finset V,μ.real (W ⁻¹' (bad:Set V))≤2*(1-ν.real univ) ∧
      ∀ (hit:Finset V) (E:Set X), (∀ i∈hit,i∉bad) → (W ⁻¹' (hit:Set V))⊆E →
        μ.real (W ⁻¹' (hit:Set V))≤2*ν.real E := by
  classical
  let m := fun w=>μ.real (W ⁻¹' {w})
  let n := fun w=>ν.real (W ⁻¹' {w})
  have hn (w:V) : n w≤m w := ENNReal.toReal_mono (measure_ne_top _ _) (hν _)
  have hsum (ρ : Measure X) [IsFiniteMeasure ρ] (S:Finset V) :
      (∑ w∈S,ρ.real (W ⁻¹' {w}))=ρ.real (W ⁻¹' (S:Set V)) :=
    sum_measureReal_preimage_singleton (μ:=ρ) (f:=W) S (fun _ _=>hW (measurableSet_singleton _))
  let bad := univ.filter fun w=>2*n w<m w
  have hd (w) (hw:w∈bad) : m w≤2*(m w-n w) := by
    have h := (Finset.mem_filter.mp hw).2
    linarith
  have ht : (∑ w,(m w-n w))=1-ν.real univ := by
    simp only [Finset.sum_sub_distrib,m,n,hsum,Finset.coe_univ,Set.preimage_univ,probReal_univ]
  refine ⟨bad,?_,?_⟩
  · rw [←hsum]
    calc
      ∑ w∈bad,m w ≤ ∑ w∈bad,2*(m w-n w) := sum_le_sum hd
      _ = 2*∑ w∈bad,(m w-n w) := (Finset.mul_sum ..).symm
      _ ≤ 2*∑ w,(m w-n w) := mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _=>sub_nonneg.mpr (hn i))) (by norm_num)
      _ = _ := by rw [ht]
  · intro hit E hg hsub
    rw [←hsum]
    calc
      ∑ w∈hit,m w ≤ ∑ w∈hit,2*n w := by
        apply sum_le_sum
        intro w hw
        exact le_of_not_gt fun h=>hg w hw (mem_filter.mpr ⟨mem_univ _,h⟩)
      _ = 2*ν.real (W ⁻¹' (hit:Set V)) := by rw [←hsum,Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (measureReal_mono hsub) (by norm_num)
#print axioms select
end ConditionalPowers.WholeChildSelection
