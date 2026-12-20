import SharpChain.JointBudget
import Mathlib.Data.Finite.Sum

/-! A four-cycle-free incidence relation yields a bounded lattice with
one level of points and one level of lines. Either level may be empty. -/

noncomputable section
namespace SharpChain.Profile

variable {X Y : Type}

/-- The two sorts and their formal endpoints. -/
inductive Incidence (R : X → Y → Prop)
  | base
  | pt (x : X)
  | ln (y : Y)
  | apex

namespace Incidence
variable {R : X → Y → Prop}

instance [Finite X] [Finite Y] : Finite (Incidence R) := by
  let f : Option (Option (X ⊕ Y)) → Incidence R
    | none => base
    | some none => apex
    | some (some (.inl x)) => pt x
    | some (some (.inr y)) => ln y
  refine Finite.of_surjective f ?_
  rintro (_|x|y|_)
  · exact ⟨none,rfl⟩
  · exact ⟨some (some (.inl x)),rfl⟩
  · exact ⟨some (some (.inr y)),rfl⟩
  exact ⟨some none,rfl⟩

def below : Incidence R → Incidence R → Prop
  | base, _ => True
  | _, apex => True
  | pt x, pt z => x = z
  | pt x, ln y => R x y
  | ln y, ln z => y = z
  | _, _ => False

instance : PartialOrder (Incidence R) where
  le := below
  le_refl a := by cases a <;> simp [below]
  le_antisymm a b h k := by cases a <;> cases b <;> simp_all [below]
  le_trans a b c h k := by cases a <;> cases b <;> cases c <;> simp_all [below]

instance : OrderBot (Incidence R) where
  bot := base
  bot_le a := by change below base a; cases a <;> trivial

instance : OrderTop (Incidence R) where
  top := apex
  le_top a := by change below a apex; cases a <;> trivial

private theorem edge {a b : Incidence R} (ha : a ≠ ⊥) (hb : b ≠ ⊤) (h : a < b) :
    ∃ x y, a = pt x ∧ b = ln y ∧ R x y := by
  change a ≠ base at ha
  change b ≠ apex at hb
  have hl : below a b := h.le
  have hn := h.ne
  cases a <;> cases b <;> simp_all [below]

theorem no_rectangle (h : FourFree R) {a b u v : Incidence R}
    (ha : a ≠ ⊥) (hb : b ≠ ⊥) (hu : u ≠ ⊤) (hv : v ≠ ⊤)
    (hau : a < u) (hav : a < v) (hbu : b < u) (hbv : b < v) :
    a = b ∨ u = v := by
  obtain ⟨x,y,rfl,rfl,hxy⟩ := edge ha hu hau
  obtain ⟨z,w,rfl,rfl,hzw⟩ := edge hb hv hbv
  exact (h hxy hav.le hbu.le hzw).imp (congrArg pt) (congrArg ln)

private theorem lower_lt {a b u : Incidence R} (h : ¬ b ≤ a) (ha : a ≤ u) (hb : b ≤ u) :
    a < u := lt_of_le_of_ne ha fun e => h (hb.trans e.ge)

private theorem upper_lt {a b u : Incidence R} (h : ¬ a ≤ b) (ha : u ≤ a) (hb : u ≤ b) :
    u < a := lt_of_le_of_ne ha fun e => h (e.ge.trans hb)

theorem join_exists (h : FourFree R) (a b : Incidence R) :
    ∃ u, a ≤ u ∧ b ≤ u ∧ ∀ v, a ≤ v → b ≤ v → u ≤ v := by
  by_cases h1 : a ≤ b
  · exact ⟨b,h1,le_rfl,fun _ _ hv => hv⟩
  by_cases h2 : b ≤ a
  · exact ⟨a,le_rfl,h2,fun _ hv _ => hv⟩
  have ha : a ≠ ⊥ := fun e => h1 (e.le.trans bot_le)
  have hb : b ≠ ⊥ := fun e => h2 (e.le.trans bot_le)
  by_cases he : ∃ u, a ≤ u ∧ b ≤ u ∧ u ≠ ⊤
  · obtain ⟨u,hau,hbu,hu⟩ := he
    refine ⟨u,hau,hbu,?_⟩
    intro v hav hbv
    by_cases hv : v = ⊤
    · rw [hv]; exact le_top
    have hr := no_rectangle h ha hb hu hv (lower_lt h2 hau hbu) (lower_lt h2 hav hbv)
      (lower_lt h1 hbu hau) (lower_lt h1 hbv hav)
    exact (hr.resolve_left fun e => h1 e.le).le
  exact ⟨⊤,le_top,le_top,fun v hv hv' =>
    (show v = ⊤ from Classical.byContradiction fun hn => he ⟨v,hv,hv',hn⟩).ge⟩

theorem meet_exists (h : FourFree R) (a b : Incidence R) :
    ∃ u, u ≤ a ∧ u ≤ b ∧ ∀ v, v ≤ a → v ≤ b → v ≤ u := by
  by_cases h1 : a ≤ b
  · exact ⟨a,le_rfl,h1,fun _ hv _ => hv⟩
  by_cases h2 : b ≤ a
  · exact ⟨b,h2,le_rfl,fun _ _ hv => hv⟩
  have ha : a ≠ ⊤ := fun e => h2 (le_top.trans e.ge)
  have hb : b ≠ ⊤ := fun e => h1 (le_top.trans e.ge)
  by_cases he : ∃ u, u ≤ a ∧ u ≤ b ∧ u ≠ ⊥
  · obtain ⟨u,hua,hub,hu⟩ := he
    refine ⟨u,hua,hub,?_⟩
    intro v hva hvb
    by_cases hv : v = ⊥
    · rw [hv]; exact bot_le
    have hr := no_rectangle h hu hv ha hb (upper_lt h1 hua hub) (upper_lt h2 hub hua)
      (upper_lt h1 hva hvb) (upper_lt h2 hvb hva)
    exact (hr.resolve_right fun e => h1 e.le).ge
  exact ⟨⊥,bot_le,bot_le,fun v hv hv' =>
    (show v = ⊥ from Classical.byContradiction fun hn => he ⟨v,hv,hv',hn⟩).le⟩

/-- No computation of the joins or meets is used in the weighted calculation. -/
@[reducible] def lattice (h : FourFree R) : Lattice (Incidence R) where
  sup a b := (join_exists h a b).choose
  le_sup_left a b := (join_exists h a b).choose_spec.1
  le_sup_right a b := (join_exists h a b).choose_spec.2.1
  sup_le a b c := (join_exists h a b).choose_spec.2.2 c
  inf a b := (meet_exists h a b).choose
  inf_le_left a b := (meet_exists h a b).choose_spec.1
  inf_le_right a b := (meet_exists h a b).choose_spec.2.1
  le_inf a b c := (meet_exists h b c).choose_spec.2.2 a

def rank (d : ℕ) : Incidence R → ℕ
  | base => 0
  | pt _ => 1
  | ln _ => 2
  | apex => d

theorem rank_strict {d : ℕ} (hd : 2 ≤ d) (hy : ∀ _ : Y, 2 < d) :
    StrictMono (rank (R := R) d) := by
  intro a b h
  have hl : below a b := h.le
  have hn := h.ne
  cases a <;> cases b <;> simp_all [below, rank] <;> first | omega | apply hy; assumption

end Incidence
end SharpChain.Profile
