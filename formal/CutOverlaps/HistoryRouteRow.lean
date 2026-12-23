import CutOverlaps.HistoryRouteUniform
import CutOverlaps.ClockPacketTests

/-! A whole suffix of actual records may be retained in the side
information. The Bernoulli cut remains exact with null letters. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Route
open Cells Dictionary Line Angles
open DistinctPressure.PacketGain DistinctPressure.PacketGain.Clock

variable {K : Set unitInterval} (q : Source K) {l : ℕ} (i : Fin l)

abbrev Tail (A : Type) {l : ℕ} (i : Fin l) := {j : Fin l // i < j} → A

theorem row_prob (l : ℕ) : IsProbabilityMeasure (row q l) :=
  Measure.isProbabilityMeasure_map (measurable_block 0 l).aemeasurable

theorem current :
    MeasurePreserving (fun w : Word q.A l => w i) (row q l) q.ν := by
  refine ⟨measurable_pi_apply _,?_⟩
  rw [row,marginal,Measure.map_map (measurable_pi_apply _) (measurable_block _ _)]
  exact Measure.infinitePi_map_eval (fun _ : ℤ => q.ν) ((0:ℕ) + (i.val:ℤ))

theorem current_entropy (P D : Cells q.A) :
    entropy (row q l) univ (P.read (measurable_pi_apply i)) (D.read (measurable_pi_apply i)) =
      entropy q.ν univ P D := by
  letI := row_prob q l
  rw [read_entropy,(current q i).map_eq]

theorem current_joint (a : q.A) (t : Tail q.A i) :
    (row q l).real {w | (tail i w,w i) = (t,a)} =
    (row q l).real {w | tail i w = t} * q.ν.real {a} := by
  let V := {w : Word q.A l | tail i w = t}
  let U := {w : Word q.A l | (tail i w,w i) = (t,a)}
  let cut : ℤ := (i.val:ℤ)+1
  have mp : MeasurePreserving (block 0 l ∘ splice cut)
      (q.paths.prod q.paths) (row q l) :=
    (show MeasurePreserving (block 0 l) q.paths (row q l)
      from ⟨measurable_block _ _,rfl⟩).comp ⟨measurable_splice _,independent_splice q.ν _⟩
  have pre : (block 0 l ∘ splice cut) ⁻¹' U =
      ((fun w : Path q.A => w i.val) ⁻¹' {a}) ×ˢ (block 0 l ⁻¹' V) := by
    ext z
    have h : tail i (block 0 l (splice cut z)) = tail i (block 0 l z.2) := by
      funext j
      have gt := j.property
      simp only [tail,block,splice,Nat.cast_zero,zero_add,
        if_neg (show ¬ ((j.val.val:ℤ) < cut) by unfold cut; omega)]
    change (tail i (block 0 l (splice cut z)),block 0 l (splice cut z) i) = (t,a) ↔
      z.1 i.val = a ∧ tail i (block 0 l z.2) = t
    rw [Prod.ext_iff]
    simp only [h,block,Nat.cast_zero,zero_add,splice,
      if_pos (show (i.val:ℤ)<cut by unfold cut; omega), and_comm]
  have letter : MeasurePreserving (fun w : Path q.A => w i.val) q.paths q.ν :=
    ⟨measurable_pi_apply _,Measure.infinitePi_map_eval (fun _ : ℤ => q.ν) _⟩
  have whole : MeasurePreserving (block 0 l) q.paths (row q l) := ⟨measurable_block _ _,rfl⟩
  rw [←mp.measureReal_preimage (Set.to_countable U).measurableSet.nullMeasurableSet,pre,
    measureReal_prod_prod,letter.measureReal_preimage (measurableSet_singleton _).nullMeasurableSet,
    whole.measureReal_preimage (Set.to_countable V).measurableSet.nullMeasurableSet,mul_comm]

end CutOverlaps.History.Route
