import CutOverlaps.SignalCopies

/-! Every sampled coordinate has its prescribed law and agrees
with the first coordinate on the spelling, almost surely. -/

noncomputable section
open Set MeasureTheory
namespace CutOverlaps.Signal.Copies

variable {Ω J : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Cells Ω} [Fintype J] (q : Copies μ X J)

def get (i : J) (x : Ω × (J → Ω)) := x.2 i

omit [Fintype J] in
theorem measurable_get (i : J) : Measurable (get (Ω := Ω) i) :=
  (measurable_pi_apply i).comp measurable_snd

theorem rectangle_row (U : Set Ω) (mem : U ∈ X.parts) (B : Set (J → Ω)) :
    q.law (U ×ˢ B) = μ U * q.trial U B := by
  rw [q.rectangle,Finset.sum_eq_single_of_mem U mem,inter_self]
  intro V hv ne
  have eq : U ∩ V = ∅ := eq_empty_of_forall_notMem fun x hx =>
    ne ((X.eq_of_mem hv hx.2).symm.trans (X.eq_of_mem mem hx.1))
  rw [eq,measure_empty,zero_mul]

theorem one_row (U : Set Ω) (mem : U ∈ X.parts) (i : J) {B : Set Ω} (mB : MeasurableSet B) :
    q.law (U ×ˢ (Function.eval i ⁻¹' B)) = q.site i (B ∩ U) := by
  letI := q.draw_prob U mem
  rw [q.rectangle_row U mem,trial,
    (measurePreserving_eval (q.draw U) i).measure_preimage mB.nullMeasurableSet,q.row_site U mem]

theorem coordinate (i : J) : MeasurePreserving (get i) q.law (q.site i) := by
  refine ⟨measurable_get i,Measure.ext fun A mA => ?_⟩
  rw [Measure.map_apply (measurable_get i) mA,
    show get (Ω := Ω) i ⁻¹' A = univ ×ˢ (Function.eval i ⁻¹' A) by ext; simp [get],q.rectangle]
  have sum := measure_biUnion_finset (X.disjoint A)
    (fun U mem => mA.inter (X.part_meas mem)) (μ := q.site i)
  rw [X.cover] at sum
  refine Eq.trans ?_ sum.symm
  refine Finset.sum_congr rfl fun U mem => ?_
  rw [univ_inter,←q.one_row U mem i mA,q.rectangle_row U mem]

theorem aligned (i : J) : ∀ᵐ z ∂q.law, get i z ∈ X.atPoint z.1 := by
  have row : ∀ U : ↥X.parts, ∀ᵐ z ∂q.law, z.1 ∈ U.val → get i z ∈ U.val := by
    intro U
    apply ae_iff.mpr
    have sub : {z | ¬ (z.1 ∈ U.val → get i z ∈ U.val)} ⊆
        U.val ×ˢ (Function.eval i ⁻¹' U.valᶜ) := by
      rintro z hz
      push Not at hz
      exact hz
    apply measure_mono_null sub
    rw [q.one_row U.val U.property i (X.part_meas U.property).compl,compl_inter_self,measure_empty]
  filter_upwards [ae_all_iff.mpr row] with z hz
  exact hz ⟨_,X.finite.mem_toFinset.mpr (mem_range_self z.1)⟩ (X.mem z.1)

end CutOverlaps.Signal.Copies
