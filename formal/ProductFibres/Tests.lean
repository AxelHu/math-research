import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.Data.Set.Countable

/-!
The label reduction in Section 2. Each index is a *pair* of equal-length
words; R i is the span of the orbit of the affine difference columns.
The acts of choosing a subspace and testing an exact equality need
not be measurable. A fixed countable family reproduces every partition.
-/

namespace ProductFibres

variable {K E I : Type*} [Field K] [AddCommGroup E] [Module K E]
variable [FiniteDimensional K E] [Countable I]

theorem countable_tests (R : I → Submodule K E) :
    ∃ S : Set (Submodule K E), S.Countable ∧
      (∀ W ∈ S, ∃ t : Finset I, W = ⨆ i ∈ t, R i) ∧
      ∀ V : Submodule K E, ∃ W ∈ S, W ≤ V ∧ ∀ i, R i ≤ W ↔ R i ≤ V := by
  classical
  let f : Finset I → Submodule K E := fun t => ⨆ i ∈ t, R i
  refine ⟨Set.range f, Set.countable_range _, ?_, ?_⟩
  · rintro _ ⟨t, rfl⟩
    exact ⟨t, rfl⟩
  intro V
  let J := { i : I // R i ≤ V }
  let W := ⨆ i : J, R i.val
  have hc : IsCompactElement W := (Submodule.fg_iff_compact W).mp
    (IsNoetherian.noetherian W)
  obtain ⟨t, ht⟩ := CompleteLattice.IsCompactElement.exists_finset_of_le_iSup _ hc (fun i : J => R i.val) le_rfl
  let s := t.image Subtype.val
  have hv : f s ≤ V := by
    refine iSup_le fun i => iSup_le fun hi => ?_
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hi
    exact u.property
  refine ⟨f s, ⟨s, rfl⟩, hv, fun i => ⟨fun hi => hi.trans hv, fun hi => ?_⟩⟩
  have hw : R i ≤ W := le_iSup (fun u : J => R u.val) ⟨i, hi⟩
  exact hw.trans (ht.trans (iSup_le fun u => iSup_le fun hu =>
    le_iSup_of_le u.val <| le_iSup_of_le (Finset.mem_image_of_mem Subtype.val hu) le_rfl))

/-- A uniform list of witnesses for every threshold applied to the
label prices. The containment condition represents invisible tests. -/
theorem invisible_witnesses (R : I → Submodule K E)
    (price : Submodule K E → Prop)
    (heq : ∀ U V, (∀ i, R i ≤ U ↔ R i ≤ V) → (price U ↔ price V)) :
    ∃ S : Set (Submodule K E), S.Countable ∧
    ∀ D : Submodule K E,
      (∃ V ≤ D, price V) ↔ (∃ W ∈ S, W ≤ D ∧ price W) := by
  obtain ⟨S, hs, _, h⟩ := countable_tests R
  refine ⟨S, hs, fun D => ⟨?_, ?_⟩⟩
  · rintro ⟨V, hv, hp⟩
    obtain ⟨W, hw, hle, hwv⟩ := h V
    exact ⟨W, hw, hle.trans hv, (heq W V hwv).mpr hp⟩
  · rintro ⟨W, _, hw, hp⟩
    exact ⟨W, hw, hp⟩

end ProductFibres
