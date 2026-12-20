import MobiusOverlaps.InsertWord

/-! Replacing a block by a word of positive marginal probability
gives a law equivalent to the restriction to its cylinder. -/

noncomputable section
open MeasureTheory Set
namespace MobiusOverlaps.Cuts.Process

variable {A : Type*} [MeasurableSpace A] [Countable A] (p : Process A)
  {a : ℕ} {b : ℤ} {v : Word A a}

theorem replacement_ac (hv : p.law (occurrence b v) ≠ 0) :
    p.law.map (replaceWord b v) ≪ p.law := by
  refine Measure.AbsolutelyContinuous.mk fun S hs h => ?_
  rw [Measure.map_apply (measurable_replaceWord _ _) hs]
  apply (p.mutual_cut b).2
  rw [p.joint_null _ (hs.preimage (measurable_replaceWord _ _))]
  have sec := (p.joint_null b hs).mp (p.cut_ac b h)
  filter_upwards [sec] with x hx
  have m : MeasurableSet {y | splice b (x,y) ∈ S} :=
    hs.preimage ((measurable_splice _).comp (measurable_const.prodMk measurable_id))
  refine p.left_pair_null (b := b+a) hv m hx ?_
  intro u hu y hy
  change splice b (x,splice (b+a) (u,y)) ∈ S
  rw [nested_splice hu]
  exact hy

theorem replacement_equivalent [MeasurableSingletonClass A] (hv : p.law (occurrence b v) ≠ 0) :
    p.law.map (replaceWord b v) ≪ p.law.restrict (occurrence b v) ∧
    p.law.restrict (occurrence b v) ≪ p.law.map (replaceWord b v) := by
  constructor
  · refine Measure.AbsolutelyContinuous.mk fun S hs h => ?_
    rw [Measure.restrict_apply hs] at h
    have m := measurable_replaceWord b v
    have t := p.replacement_ac hv h
    rw [Measure.map_apply m (hs.inter (measurable_occurrence _ _))] at t
    rw [Measure.map_apply m hs]
    refine measure_mono_null ?_ t
    intro x hx
    exact ⟨hx,replaced b v x⟩
  · refine Measure.AbsolutelyContinuous.mk fun S hs h => ?_
    rw [Measure.map_apply (measurable_replaceWord _ _) hs] at h
    rw [Measure.restrict_apply hs]
    exact measure_mono_null (fun x hx => show replaceWord b v x ∈ S from
      (replaced_fixed hx.2).symm ▸ hx.1) h

omit [Countable A] in
theorem occurrence_pos [Finite A] [MeasurableSingletonClass A] (hp : p.Positive)
    (b : ℤ) (v : Word A a) : p.law (occurrence b v) ≠ 0 := by
  have e := p.shift_measure (cylinder_measurable 0 v) b
  rw [←occurrence_shift] at e
  intro h
  apply (p.cylinder_pos hp v).ne'
  rw [←e,measureReal_def,h,ENNReal.toReal_zero]

end MobiusOverlaps.Cuts.Process
