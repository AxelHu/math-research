module
public import Mathlib.Order.ModularLattice

/-!
# One defect of invariance under commuting operators
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Blowdown

variable {L : Type*} [Lattice L] {z w : L ≃o L} {U V P D : L}

/-- On the space of fractions, z and w induce order isomorphisms.
Admissibility is stability under w and zw. -/
def Admissible (z w : L ≃o L) (U : L) : Prop :=
  w U ≤ U ∧ z (w U) ≤ U

/-- An incoming line at V or, equivalently, an outgoing line at P. -/
structure Pair (z w : L ≃o L) (P V : L) : Prop where
  cover : P ⋖ V
  low : w V ≤ P
  high : z P ≤ V

def lower (z : L ≃o L) (U : L) : L := U ⊓ z.symm U
def raise (z : L ≃o L) (U : L) : L := U ⊔ z U

lemma lower_le (z : L ≃o L) (U : L) : lower z U ≤ U := inf_le_left
lemma le_raise (z : L ≃o L) (U : L) : U ≤ raise z U := le_sup_left

lemma le_lower : P ≤ lower z V ↔ P ≤ V ∧ z P ≤ V := by
  rw [lower, le_inf_iff, z.le_symm_apply]

lemma raise_le : raise z P ≤ V ↔ P ≤ V ∧ z P ≤ V := by
  rw [raise, sup_le_iff]

lemma lower_map (z : L ≃o L) (U : L) : z (lower z U) = U ⊓ z U := by
  rw [lower, z.map_inf, z.apply_symm_apply, inf_comm]

lemma cover_map (z : L ≃o L) (h : P ⋖ V) : z P ⋖ z V := by
  refine ⟨z.strictMono h.lt, ?_⟩
  intro Y h1 h2
  have a := z.symm.strictMono h1
  have b := z.symm.strictMono h2
  rw [z.symm_apply_apply] at a b
  exact h.2 a b

lemma Pair.top (t : Pair z w P V) : Admissible z w V :=
  ⟨t.low.trans t.cover.le, (z.monotone t.low).trans t.high⟩

lemma Pair.bottom (t : Pair z w P V) (hw : Function.Commute z w) :
    Admissible z w P := by
  refine ⟨(w.monotone t.cover.le).trans t.low, ?_⟩
  rw [hw P]
  exact (w.monotone t.high).trans t.low

lemma Pair.lower_eq (t : Pair z w P V) (h : ¬ z V ≤ V) : lower z V = P := by
  refine (t.cover.eq_or_eq (le_lower.mpr ⟨t.cover.le, t.high⟩) (lower_le z V)).resolve_right ?_
  intro eq
  exact h (le_lower.mp eq.ge).2

lemma Pair.raise_eq (t : Pair z w P V) (h : ¬ z P ≤ P) : raise z P = V := by
  refine (t.cover.eq_or_eq (le_raise z P) (raise_le.mpr ⟨t.cover.le, t.high⟩)).resolve_left ?_
  intro eq
  exact h (raise_le.mp eq.le).2

variable [IsModularLattice L]

/-- One-dimensional defect of the image and one-dimensional defect
of the inverse image are equivalent, with no finiteness assumption. -/
theorem defect_iff (z : L ≃o L) (U : L) : U ⋖ raise z U ↔ lower z U ⋖ U := by
  constructor
  · intro h
    have e : U ⊓ z U ⋖ z U := inf_covBy_of_covBy_sup_left h
    have f := cover_map z.symm e
    rw [← lower_map, z.symm_apply_apply, z.symm_apply_apply] at f
    exact f
  · intro h
    have e := cover_map z h
    rw [lower_map] at e
    exact covBy_sup_of_inf_covBy_right e

def Defect (z w : L ≃o L) (U : L) : Prop :=
  Admissible z w U ∧ U ⋖ raise z U

omit [IsModularLattice L] in
lemma Defect.unstable (t : Defect z w U) : ¬ z U ≤ U := fun e =>
  t.2.lt.not_ge (raise_le.mpr ⟨le_rfl, e⟩)

theorem Defect.incoming (t : Defect z w U) : Pair z w (lower z U) U :=
  ⟨(defect_iff z U).mp t.2, le_lower.mpr t.1,
    (le_lower.mp (le_refl (lower z U))).2⟩

omit [IsModularLattice L] in
theorem Defect.outgoing (t : Defect z w U) (hw : Function.Commute z w) :
    Pair z w U (raise z U) := by
  refine ⟨t.2, ?_, le_sup_right⟩
  rw [raise, w.map_sup, ← hw U]
  exact sup_le t.1.1 t.1.2

theorem Pair.defect_top (t : Pair z w P V) (h : ¬ z V ≤ V) : Defect z w V := by
  refine ⟨t.top, (defect_iff z V).mpr ?_⟩
  rw [t.lower_eq h]
  exact t.cover

omit [IsModularLattice L] in
theorem Pair.defect_bottom (t : Pair z w P V) (hw : Function.Commute z w)
    (h : ¬ z P ≤ P) : Defect z w P := by
  refine ⟨t.bottom hw, ?_⟩
  rw [t.raise_eq h]
  exact t.cover

theorem incoming_iff (h : ¬ z U ≤ U) :
    Pair z w P U ↔ Defect z w U ∧ P = lower z U := by
  constructor
  · exact fun t => ⟨t.defect_top h, (t.lower_eq h).symm⟩
  · rintro ⟨t, rfl⟩
    exact t.incoming

omit [IsModularLattice L] in
theorem outgoing_iff (hw : Function.Commute z w) (h : ¬ z U ≤ U) :
    Pair z w U V ∧ V ≤ D ↔ Defect z w U ∧ V = raise z U ∧ raise z U ≤ D := by
  constructor
  · rintro ⟨t, sub⟩
    exact ⟨t.defect_bottom hw h, (t.raise_eq h).symm, (t.raise_eq h).le.trans sub⟩
  · rintro ⟨t, rfl, sub⟩
    exact ⟨t.outgoing hw, sub⟩

end Blowdown

end
end CommutingLifts
