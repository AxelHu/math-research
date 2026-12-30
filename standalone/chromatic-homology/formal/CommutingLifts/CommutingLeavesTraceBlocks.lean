module
public import CommutingLifts.CommutingLeavesBasins

/-!
# Ordered nonempty admissible traces with a distinguished final block
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace CommutingLeaves

open Finset
open scoped Classical

namespace Reconstruction

variable {V Ω : Type*} (G : SimpleGraph V) (x : V) (col : Ω → V)

/-- The distinguished slot is numbered zero. The other slots are ordered.
Only the comparisons of equal or adjacent letters within one slot are saved. -/
abbrev Table (Ω : Type*) (s : ℕ) := (Ω → Fin (s+1)) × (Ω → Ω → Prop)

def record (s : ℕ) (f : Ω → Fin (s+1)) (h : Ω → ℕ) : Table Ω s :=
  (f, fun a b => f a = f b ∧ (col a = col b ∨ G.Adj (col a) (col b)) ∧ h a < h b)

def Admissible (w : Ω) (s : ℕ) (t : Table Ω s) : Prop :=
  t.1 w = 0 ∧ Function.Surjective t.1 ∧
  ∃ h : Ω → ℕ, Function.Injective h ∧ t = record G col s t.1 h ∧
    ∀ a, G.Adj (col a) x ∨ ∃ b, t.1 b = t.1 a ∧ G.Adj (col a) (col b) ∧ h b < h a

abbrev Blocks (w : Ω) (s : ℕ) := {t // Admissible G x col w s t}

variable {G x col} {w : Ω} {s : ℕ}

/-- The occurrence names may be changed consistently within each colour. -/
def relabel (t u : Blocks G x col w s) : Prop :=
  ∃ e : Equiv.Perm Ω, (∀ a, col (e a) = col a) ∧
    (∀ a, u.val.1 (e a) = t.val.1 a) ∧
    ∀ a b, u.val.2 (e a) (e b) ↔ t.val.2 a b

def sameTraces (G : SimpleGraph V) (x : V) (col : Ω → V) (w : Ω) (s : ℕ) :
    Setoid (Blocks G x col w s) where
  r := relabel
  iseqv := by
    constructor
    · intro t
      exact ⟨Equiv.refl Ω,fun _ => rfl,fun _ => rfl,fun _ _ => Iff.rfl⟩
    · rintro t u ⟨e,hc,hf,hr⟩
      refine ⟨e.symm, fun a => ?_, fun a => ?_, fun a b => ?_⟩
      · simpa using (hc (e.symm a)).symm
      · simpa using (hf (e.symm a)).symm
      · simpa using (hr (e.symm a) (e.symm b)).symm
    · rintro t u v ⟨e,hc,hf,hr⟩ ⟨d,kc,kf,kr⟩
      exact ⟨e.trans d, fun a => (kc (e a)).trans (hc a),
        fun a => (kf (e a)).trans (hf a), fun a b => (kr (e a) (e b)).trans (hr a b)⟩

variable (G x col) in
def count (w : Ω) (s : ℕ) := Nat.card (Quotient (sameTraces G x col w s))

variable [Fintype Ω]

theorem count_positive : 0 < count G x col w s ↔ Nonempty (Blocks G x col w s) := by
  rw [count, Nat.card_pos_iff]
  constructor
  · rintro ⟨⟨q⟩,_⟩
    obtain ⟨u,_⟩ := Quotient.exists_rep q
    exact ⟨u⟩
  · rintro ⟨t⟩
    exact ⟨⟨Quotient.mk _ t⟩, inferInstance⟩

omit [Fintype Ω] in
theorem hitsAnchor (t : Blocks G x col w s) (a : Ω) :
    ∃ b : Anchor G x col, t.val.1 b.val = t.val.1 a := by
  obtain ⟨h,_,_,step⟩ := t.property.2.2
  suffices ∀ n, ∀ o, h o = n → ∃ b : Anchor G x col, t.val.1 b.val = t.val.1 o from
    this _ a rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rintro o rfl
    rcases step o with e|⟨u,hu,_,lt⟩
    · exact ⟨⟨o,e⟩,rfl⟩
    · obtain ⟨b,hb⟩ := ih _ lt u rfl
      exact ⟨b,hb.trans hu⟩

theorem block_bound (h : 0 < count G x col w s) :
    s+1 ≤ Fintype.card (Anchor G x col) := by
  obtain ⟨t⟩ := count_positive.mp h
  have onto : Function.Surjective (fun o : Anchor G x col => t.val.1 o.val) := by
    intro i
    obtain ⟨a,rfl⟩ := t.property.2.1 i
    exact hitsAnchor t a
  simpa only [Fintype.card_fin] using Fintype.card_le_of_surjective _ onto

theorem block_attained (hg : G.Connected) (hc : Covers x col)
    (h : Fintype.card (Anchor G x col) = s+1) :
    0 < count G x col w s := by
  let e := Fintype.equivFinOfCardEq h
  let swap := Equiv.swap (e (basin hg hc w)) (0 : Fin (s+1))
  let f : Ω → Fin (s+1) := swap ∘ e ∘ basin hg hc
  have hs : Function.Surjective f := by
    apply swap.surjective.comp
    exact e.surjective.comp (fun a => ⟨a.val,basin_at hg hc a⟩)
  apply count_positive.mpr
  refine ⟨⟨record G col s f (orderByDist G x col), ?_, hs, orderByDist G x col,
    orderByDist_injective, rfl, ?_⟩⟩
  · exact Equiv.swap_apply_left _ _
  · intro o
    by_cases hn : G.Adj (col o) x
    · exact .inl hn
    obtain ⟨u,he,ha,hl⟩ := basin_step hg hc o hn
    exact .inr ⟨u,congrArg (swap ∘ e) he, ha, orderByDist_lt hl⟩

end Reconstruction

end CommutingLeaves

end
end CommutingLifts
