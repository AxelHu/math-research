import CutOverlaps.MissPoint
import CutOverlaps.FixedCriterion
import Mathlib.MeasureTheory.Measure.Typeclasses.NoAtoms

/-! The same criterion governs absence of atoms, including
the image law in an ambient space. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts
namespace CutOverlaps.Phase.Presentation
open Components

variable {A X Y K : Type*} [MeasurableSpace A] [MetricSpace X] [CompactSpace X]
    [Fintype A] [Nonempty A] [MeasurableSingletonClass A]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {f : A → Action X} (s : Presentation f K) (p : Process A)

theorem no_atoms_iff (hp : p.Positive) (shrink : Shrinking f)
    (inj : ∀ i, Function.Injective (f i).map)
    (e : X → Y) (emb : Function.Injective e) (m : Measurable (e ∘ s.point)) :
    NoAtoms (p.law.map (e ∘ s.point)) ↔ Avoid.Moving f := by
  constructor
  · rintro h ⟨z,fixed⟩
    have null := h.measure_singleton (e z)
    have all : (e ∘ s.point) ⁻¹' {e z} = univ :=
      eq_univ_iff_forall.mpr fun x => congrArg e (s.pinned shrink fixed x)
    rw [Measure.map_apply m (measurableSet_singleton _),all,measure_univ] at null
    exact one_ne_zero null
  · intro moves
    constructor
    intro y
    rw [Measure.map_apply m (measurableSet_singleton _)]
    by_cases image : y ∈ range e
    · obtain ⟨z,rfl⟩ := image
      exact measure_mono_null (fun x hx => emb hx) (s.singleton_null p hp shrink moves inj z)
    · have empty : (e ∘ s.point) ⁻¹' {y} = ∅ := by
        apply eq_empty_of_forall_notMem
        exact fun x hx => image ⟨s.point x,hx⟩
      rw [empty,measure_empty]

end CutOverlaps.Phase.Presentation
