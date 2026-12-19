import ConditionalPowers.OriginalCountablePlanes
import ConditionalPowers.ProjectionExceptionalSet

/-! The actual failure set and the two budgets in the Grassmann cover. -/

noncomputable section
namespace ConditionalPowers.SchubertReadout
open Set MeasureTheory ProjectionExceptionalSet OriginalCountablePlanes
open scoped ENNReal

variable {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
  [FiniteDimensional ℝ Z] {k d e : ℕ} {Good : Submodule ℝ Z → Prop}

/-- Retain the original countable Schubert decomposition. The labels
are the actual source subspace and permitted rank. -/
abbrev Covered (k d e : ℕ) (Good : Submodule ℝ Z → Prop) :=
  OriginalCountablePlanes.Except k (d : ℝ≥0∞) (e : ℝ≥0∞) Good

theorem bound (h : Covered k d e Good) (he : e ≤ d) :
    dimH (exceptional k Good) ≤ (d : ℝ≥0∞) := by
  obtain ⟨D,R,_,hd,_,hr,law⟩ := h
  have sub : exceptional k Good ⊆ Bad k D ∪ R := by
    rintro _ ⟨K,hK,rfl,hfail⟩
    exact of_not_not (mt (law K hK) hfail)
  apply (dimH_mono sub).trans
  rw [dimH_union]
  exact max_le hd (hr.trans (Nat.cast_le.mpr he))

theorem weaken {d' : ℕ} {P : Submodule ℝ Z → Prop} (h : Covered k d e Good)
    (hd' : d ≤ d') (himp : ∀ K : Submodule ℝ Z, Module.finrank ℝ K = k → Good K → P K) :
    Covered k d' e P := by
  obtain ⟨D,R,hc,hd,hm,hr,law⟩ := h
  exact ⟨D,R,hc,hd.trans (Nat.cast_le.mpr hd'),hm,hr,
    fun K hK ho => himp K hK (law K hK ho)⟩

theorem each {D : Set (Submodule ℝ Z × ℕ)}
    (hd : dimH (Bad k D) ≤ (d : ℝ≥0∞)) (p : Submodule ℝ Z × ℕ) (hp : p ∈ D) :
    dimH (OriginalGlobalSchubert.variety k p.1 p.2) ≤ (d : ℝ≥0∞) := by
  apply le_trans _ hd
  exact dimH_mono fun _ hx => mem_iUnion.mpr ⟨p,mem_iUnion.mpr ⟨hp,hx⟩⟩

end ConditionalPowers.SchubertReadout
