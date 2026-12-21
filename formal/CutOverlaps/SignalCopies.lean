import CutOverlaps.SignalDescent
import Mathlib.MeasureTheory.Constructions.Pi

/-! Construct independent observations conditional on one
spelling. The first coordinate keeps the entire original
sample. The other coordinates have the specified laws,
which need agree only on the spelling probabilities. -/

noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CutOverlaps.Signal

structure Copies {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : Cells Ω)
    (J : Type*) where
  site : J → Measure Ω
  prob : ∀ i, IsProbabilityMeasure (site i)
  same : ∀ i, ∀ U ∈ X.parts, site i U = μ U

namespace Copies

variable {Ω J : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Cells Ω} (q : Copies μ X J)

instance probability (i : J) : IsProbabilityMeasure (q.site i) := q.prob i

def draw (U : Set Ω) (i : J) : Measure Ω :=
  if μ U = 0 then q.site i else ProbabilityTheory.cond (q.site i) U

theorem draw_prob (U : Set Ω) (mem : U ∈ X.parts) (i : J) :
    IsProbabilityMeasure (q.draw U i) := by
  unfold draw
  split
  · exact q.prob i
  · apply ProbabilityTheory.cond_isProbabilityMeasure
    rwa [q.same i U mem]

theorem row_site (U : Set Ω) (mem : U ∈ X.parts) (i : J) (B : Set Ω) :
    μ U * q.draw U i B = q.site i (B ∩ U) := by
  unfold draw
  split
  · rename_i zero
    have null : q.site i U = 0 := (q.same i U mem).trans zero
    rw [zero,zero_mul,measure_mono_null inter_subset_right null]
  · rename_i live
    rw [ProbabilityTheory.cond_apply (X.part_meas mem),q.same i U mem,←mul_assoc,
      ENNReal.mul_inv_cancel live ((q.same i U mem) ▸ measure_ne_top _ _),one_mul,inter_comm]

variable [Fintype J]

def trial (U : Set Ω) := Measure.pi (q.draw U)

def law : Measure (Ω × (J → Ω)) :=
  ∑ U ∈ X.parts, (μ.restrict U).prod (q.trial U)

theorem rectangle (A : Set Ω) (B : Set (J → Ω)) :
    q.law (A ×ˢ B) = ∑ U ∈ X.parts, μ (A ∩ U)*q.trial U B := by
  rw [law,Measure.finset_sum_apply]
  refine Finset.sum_congr rfl fun U mem => ?_
  letI := q.draw_prob U mem
  rw [trial,Measure.prod_prod,Measure.restrict_apply' (X.part_meas mem)]

theorem origin : MeasurePreserving Prod.fst q.law μ := by
  refine ⟨measurable_fst,Measure.ext fun A mA => ?_⟩
  rw [Measure.map_apply measurable_fst mA,show (Prod.fst : Ω × (J → Ω) → Ω) ⁻¹' A =
    A ×ˢ univ by ext; simp,q.rectangle]
  have sum := measure_biUnion_finset (X.disjoint A)
    (fun U mem => mA.inter (X.part_meas mem)) (μ := μ)
  rw [X.cover] at sum
  refine Eq.trans ?_ sum.symm
  refine Finset.sum_congr rfl fun U mem => ?_
  letI := q.draw_prob U mem
  rw [trial,measure_univ,mul_one]

instance normalized [IsProbabilityMeasure μ] : IsProbabilityMeasure q.law := by
  have eq := q.origin.measure_preimage (MeasurableSet.univ.nullMeasurableSet)
  rw [preimage_univ,measure_univ (μ := μ)] at eq
  exact ⟨eq⟩

end Copies
end CutOverlaps.Signal
