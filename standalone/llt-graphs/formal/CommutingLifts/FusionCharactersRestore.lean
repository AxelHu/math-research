module
public import CommutingLifts.FusionCharactersForest

/-!
# Lifting shortcut forests using a maximal set with no root
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace FusionCharacters

open Finset
open scoped Classical

namespace Forest

variable {ι : Type*} {A : ι → Prop} {f : ι → ι}

/-- Replace a specified set of arcs by shortcuts through the new vertex. -/
def lift (f : ι → ι) (P : ι → Prop) (u : ι) : Option ι → Option ι
  | none => some u
  | some i => if P i then none else some (f i)

/-- The maximal set avoiding roots and forced to go either to itself
or to the new vertex. -/
def basin (A P : ι → Prop) (f : ι → ι) (i : ι) : Prop :=
  ∃ S : ι → Prop, S i ∧ ∀ j, S j → A j ∧ (¬P j → S (f j))

theorem basin.active {P : ι → Prop} {i : ι} (h : basin A P f i) : A i := by
  obtain ⟨_,hi,a⟩ := h
  exact (a i hi).1

theorem basin.forward {P : ι → Prop} {i : ι} (h : basin A P f i)
    (p : ¬P i) : basin A P f (f i) := by
  obtain ⟨S,hi,a⟩ := h
  exact ⟨S,(a i hi).2 p,a⟩

theorem Good.lift_outside (h : Good A f) {P : ι → Prop} {u : ι}
    (hu : ¬basin A P f u) : Good (more A) (lift f P u) := by
  intro C hc z hz
  have no : ¬C none := by
    intro hi
    apply hu
    refine ⟨fun i => C (some i), (hc none hi).2, ?_⟩
    intro i he
    refine ⟨(hc (some i) he).1, fun hp => ?_⟩
    simpa [lift,hp] using (hc (some i) he).2
  cases z with
  | none => exact no hz
  | some i =>
    refine h (fun j => C (some j)) ?_ i hz
    intro j hj
    refine ⟨(hc (some j) hj).1, ?_⟩
    by_cases hp : P j
    · exact False.elim (no (by simpa [lift,hp] using (hc (some j) hj).2))
    · simpa [lift,hp] using (hc (some j) hj).2

/-- Either the prescribed free arc works or one of the used shortcuts
can be retained as the unique outgoing arc at the new vertex. -/
theorem Good.lift_choice (h : Good A f) (P : ι → Prop) (t : ι) :
    Good (more A) (lift f P t) ∨
      ∃ i, A i ∧ P i ∧ Good (more A) (lift f P (f i)) := by
  by_cases bad : basin A P f t
  · obtain ⟨i,hi,ho⟩ := h.exit (S := basin A P f) (fun _ a => a.active) t bad
    have pi : P i := Classical.byContradiction fun np => ho (hi.forward np)
    exact Or.inr ⟨i,hi.active,pi,h.lift_outside ho⟩
  · exact Or.inl (h.lift_outside bad)

end Forest

end FusionCharacters

end
end CommutingLifts
