module
public import CommutingLifts.BlowdownPair

/-!
# Moving the ambient boundary one level at a time
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Blowdown

variable {L : Type*} [Lattice L] {z w : L ≃o L} {P U V D : L}

/-- A defect-one lattice whose image leaves the specified ambient lattice. -/
structure Boundary (z w : L ≃o L) (D V : L) : Prop where
  defect : Defect z w V
  inside : V ≤ D
  outside : ¬ z V ≤ D

lemma Boundary.not_lower (h : Boundary z w D V) : ¬ V ≤ lower z D :=
  fun v => h.outside (le_lower.mp v).2

lemma Pair.in_lower (t : Pair z w P V) (v : V ≤ D) : P ≤ lower z D :=
  le_lower.mpr ⟨t.cover.le.trans v, t.high.trans v⟩

lemma Pair.section (t : Pair z w P V) (v : V ≤ D) (e : ¬ V ≤ lower z D) :
    V ⊓ lower z D = P := by
  apply (t.cover.eq_or_eq (le_inf t.cover.le (t.in_lower v)) inf_le_left).resolve_right
  intro id
  exact e (id.ge.trans inf_le_right)

lemma lift_inside (s : P ≤ lower z D) : raise z P ≤ D :=
  raise_le.mpr (le_lower.mp s)

variable [IsModularLattice L]

theorem Boundary.section (h : Boundary z w D V) : V ⊓ lower z D = lower z V :=
  h.defect.incoming.section h.inside h.not_lower

theorem boundary_iff : Boundary z w D V ↔
    ∃ P, Pair z w P V ∧ V ≤ D ∧ ¬ V ≤ lower z D := by
  constructor
  · intro h
    exact ⟨_, h.defect.incoming, h.inside, h.not_lower⟩
  · rintro ⟨P, t, v, e⟩
    have out : ¬ z V ≤ D := fun f => e (le_lower.mpr ⟨v, f⟩)
    exact ⟨t.defect_top (fun f => out (f.trans v)), v, out⟩

/-- If the lower lattice is unstable we descend exactly one ambient level. -/
theorem Boundary.descend (h : Boundary z w D V) (hw : Function.Commute z w)
    (hu : ¬ z (lower z V) ≤ lower z V) :
    Boundary z w (lower z D) (lower z V) := by
  have t := h.defect.incoming
  refine ⟨t.defect_bottom hw hu, t.in_lower h.inside, ?_⟩
  intro f
  apply h.not_lower
  rw [← t.raise_eq hu]
  exact raise_le.mpr ⟨t.in_lower h.inside, f⟩

theorem Boundary.ascend (h : Boundary z w (lower z D) P)
    (hw : Function.Commute z w) : Boundary z w D (raise z P) := by
  refine boundary_iff.mpr ⟨P, h.defect.outgoing hw, lift_inside h.inside, ?_⟩
  intro f
  exact h.outside (raise_le.mp f).2

/-- Otherwise the pair consists of a stable lattice with an outgoing
line newly allowed at the current level. -/
structure NewLine (z w : L ≃o L) (D : L) (x : L × L) : Prop where
  pair : Pair z w x.1 x.2
  stable : z x.1 ≤ x.1
  inside : x.2 ≤ D
  fresh : ¬ x.2 ≤ lower z D

def drop (z w : L ≃o L) (D : L) (hw : Function.Commute z w)
    (x : {V // Boundary z w D V}) :
    {P // Boundary z w (lower z D) P} ⊕ {v // NewLine z w D v} := by
  classical
  by_cases h : z (lower z x.1) ≤ lower z x.1
  · exact .inr ⟨(lower z x.1, x.1), x.2.defect.incoming, h, x.2.inside, x.2.not_lower⟩
  · exact .inl ⟨_, x.2.descend hw h⟩

def back (z w : L ≃o L) (D : L) (hw : Function.Commute z w) :
    {P // Boundary z w (lower z D) P} ⊕ {v // NewLine z w D v} →
       {V // Boundary z w D V}
  | .inl p => ⟨_, p.2.ascend hw⟩
  | .inr v => ⟨v.1.2, boundary_iff.mpr ⟨_, v.2.pair, v.2.inside, v.2.fresh⟩⟩

/-- Set-level boundary recursion with disjoint alternatives and explicit inverse. -/
def boundaryEquiv (z w : L ≃o L) (D : L) (hw : Function.Commute z w) :
    {V // Boundary z w D V} ≃
      {P // Boundary z w (lower z D) P} ⊕ {v // NewLine z w D v} where
  toFun := drop z w D hw
  invFun := back z w D hw
  left_inv x := by
    unfold drop
    split
    · rfl
    · rename_i h
      apply Subtype.ext
      exact x.2.defect.incoming.raise_eq h
  right_inv y := by
    cases y with
    | inl p =>
      have low := (p.2.defect.outgoing hw).lower_eq (p.2.ascend hw).defect.unstable
      unfold drop
      split
      · rename_i h
        change z (lower z (raise z p.1)) ≤ lower z (raise z p.1) at h
        rw [low] at h
        exact False.elim (p.2.defect.unstable h)
      · apply congrArg Sum.inl
        apply Subtype.ext
        exact low
    | inr v =>
      have h := (back z w D hw (.inr v)).2.defect.unstable
      have low := v.2.pair.lower_eq h
      unfold drop
      split
      · apply congrArg Sum.inr
        apply Subtype.ext
        exact Prod.ext low rfl
      · rename_i hu
        change ¬ z (lower z v.1.2) ≤ lower z v.1.2 at hu
        rw [low] at hu
        exact False.elim (hu v.2.stable)

end Blowdown

end
end CommutingLifts
