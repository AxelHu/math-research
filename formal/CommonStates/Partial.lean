import CommonStates.Dichotomy

/-!
# One nonzero absolutely continuous piece suffices

Both observations may be changed on a positive-probability event. The
changes may use the entire sample and may have unbounded countable labels.
Only the recovery of the original pair is used.
-/

open MeasureTheory Set Filter

noncomputable section

namespace CommonStates.Joint

universe u v w z

variable {X : Type u} {Y : Type v} {Ω : Type w} {ι : Type z}
variable [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Ω]

variable {Z V : Ω → X × Y} {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem not_singular_of_part {p q r : Measure Ω} (hp : r ≪ p) (hq : r ≪ q)
    (h : r univ ≠ 0) : ¬ p ⟂ₘ q := by
  rintro ⟨A, _, hA, hB⟩
  apply h
  rw [← union_compl_self A]
  exact measure_union_null (hp hA) (hq hB)

theorem not_singular_after_recovery [Countable ι] (hZ : Measurable Z) (hV : Measurable V)
    (recov : Branches V Z ι) {ν : Measure Ω} [IsFiniteMeasure ν]
    (hν : ν ≪ μ)
    {α : Measure X} {β : Measure Y} [IsFiniteMeasure α] [IsFiniteMeasure β]
    (hn : ¬ ν.map V ⟂ₘ α.prod β) :
    ¬ μ.map Z ⟂ₘ (μ.map Z).fst.prod (μ.map Z).snd := by
  obtain ⟨A, hA, hq, hreg⟩ := ac_region (ν.map V) (α.prod β)
  let r := ν.restrict (V ⁻¹' A)
  have hr : r ≪ μ := Measure.absolutelyContinuous_restrict.trans hν
  have hv : r.map V ≪ α.prod β := by
    rw [← Measure.restrict_map hV hA]
    exact hreg
  have hac : r.map V ≪ (μ.map V).fst.prod (μ.map V).snd :=
    through_marginals (hr.map hV) (from_product hv)
  apply not_singular_of_part (hr.map hZ) (branches hV hZ recov hr hac)
  rw [Measure.map_apply hZ MeasurableSet.univ, preimage_univ, Measure.restrict_apply_univ,
    ← Measure.map_apply hV hA]
  exact fun h => hn ⟨A, hA, h, hq⟩

theorem nonsingular_recovery [Countable ι] (hZ : Measurable Z) (hV : Measurable V)
    (recov : Branches V Z ι) {E : Set Ω}
    (hn : ¬ (μ.restrict E).map V ⟂ₘ
      ((μ.restrict E).map V).fst.prod ((μ.restrict E).map V).snd) :
    ¬ μ.map Z ⟂ₘ (μ.map Z).fst.prod (μ.map Z).snd := by
  exact not_singular_after_recovery hZ hV recov Measure.absolutelyContinuous_restrict hn

/-- Reweight, erase, and compare to an arbitrary finite product. A nonzero
overlap forces absolute continuity of the unmodified observations. -/
theorem from_partial {T : Ω → Ω} {κ : Type*} [Countable ι] [Countable κ]
    (hT : Ergodic T μ) (hZ : Measurable Z) (hV : Measurable V)
    (evolve : Branches Z (Z ∘ T) κ) (recov : Branches V Z ι)
    {ν : Measure Ω} [IsFiniteMeasure ν] (hν : ν ≪ μ)
    {α : Measure X} {β : Measure Y} [IsFiniteMeasure α] [IsFiniteMeasure β]
    (hn : ¬ ν.map V ⟂ₘ α.prod β) :
    μ.map Z ≪ (μ.map Z).fst.prod (μ.map Z).snd :=
  (dichotomy hT hZ evolve).resolve_left (not_singular_after_recovery hZ hV recov hν hn)

end CommonStates.Joint
