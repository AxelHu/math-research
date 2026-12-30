module
public import CommutingLifts.GraphicCutsZones

/-!
# A cycle criterion at scale one, without any parity assumption
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace GraphicCuts

open Finset
open scoped Classical

variable {V : Type*}

/-- The last two indices record the signed circulation and the total
unused width on the directed walk. -/
inductive Tour (d : Bounds V) (B : Square V) (o : V) : V → ℤ → ℤ → Prop
  | nil : Tour d B o o 0 0
  | step {i : V} {c r : ℤ} (h : Tour d B o i c r) (j : V) :
      Tour d B o j (c + d i j - d j i) (r + width d i j - (distance B i j : ℤ))

variable {d : Bounds V} {B : Square V} {o i : V} {c r : ℤ}

theorem Tour.back (h : Tour d B o i c r) (hb : Tree B) :
    ∀ {j a b}, Tour d B j i a b → Tour d B j o (a-c) (b+r) := by
  induction h with
  | nil =>
    intro j a b ht
    simpa using ht
  | @step i c r h k ih =>
    intro j a b ht
    have g := ih (ht.step i)
    rw [hb.swap k i, width_sym d k i] at g
    convert g using 1 <;> omega

theorem Tour.opposite (h : Tour d B o i c r) (hb : Tree B) :
    Tour d B i o (-c) r := by
  simpa using h.back hb (Tour.nil (o := i))

/-- Twice the residual directed length along the walk, with a
telescoping endpoint correction. -/
def cost (B : Square V) (o i : V) (c r : ℤ) : ℤ :=
  c + r + B o o - B i i

theorem Tour.arc (hd : Tight d) (hb : Tree B) (o i j : V) (c r : ℤ) :
    cost B o j (c + d i j - d j i) (r + width d i j - (distance B i j : ℤ)) =
      cost B o i c r + 2 * residual d B i j := by
  rw [hd.width_eq]
  have := hb.add i j
  unfold cost residual
  omega

theorem Tour.bound (h : Tour d B o i c r) (hd : Tight d) (hb : Tree B)
    {x : V → ℤ} (hx : feasible (residual d B) x) : 2 * (x i - x o) ≤ cost B o i c r := by
  induction h with
  | nil => simp [cost]
  | @step i c r h j ih =>
    rw [Tour.arc hd hb]
    have := hx i j
    omega

def CycleTest (d : Bounds V) (B : Square V) : Prop :=
  ∀ o c r, Tour d B o o c r → -r ≤ c ∧ c ≤ r

theorem Packs.cycle (hp : Packs d B) (hd : Tight d) (hb : Tree B) : CycleTest d B := by
  obtain ⟨x,hx⟩ := hp
  intro o c r ht
  have := ht.bound hd hb hx
  have := (ht.opposite hb).bound hd hb hx
  unfold cost at *
  omega

theorem CycleTest.lower (h : CycleTest d B) (hd : Tight d) (hb : Tree B)
    (ht : Tour d B o i c r) : 0 ≤ cost B o i c r + 2 * residual d B i o := by
  have := (h _ _ _ (ht.step o)).1
  rw [← Tour.arc hd hb]
  unfold cost
  omega

theorem CycleTest.shortest (h : CycleTest d B) (hd : Tight d) (hb : Tree B) (o i : V) :
    ∃ z, (∃ c r, Tour d B o i c r ∧ cost B o i c r = z) ∧
        ∀ c r, Tour d B o i c r → z ≤ cost B o i c r := by
  let t := 2 * residual d B i o
  let Q (m : ℕ) := ∃ c r, Tour d B o i c r ∧ (cost B o i c r + t).toNat = m
  have hn : ∃ m, Q m := ⟨_,_,_,Tour.nil.step i,rfl⟩
  obtain ⟨a,b,e,hm⟩ := Nat.find_spec hn
  refine ⟨_, ⟨a,b,e,rfl⟩,?_⟩
  intro c r ht
  have g := Nat.find_min' hn (show Q (cost B o i c r + t).toNat from ⟨c,r,ht,rfl⟩)
  have hl : 0 ≤ cost B o i c r + t := h.lower hd hb ht
  omega

theorem CycleTest.packs (h : CycleTest d B) (hd : Tight d) (hb : Tree B) (o : V) :
    Packs d B := by
  choose z hz using h.shortest hd hb o
  refine ⟨fun i => z i / 2, ?_⟩
  intro i j
  obtain ⟨c,r,ht,he⟩ := (hz i).1
  have g := (hz j).2 _ _ (ht.step j)
  rw [Tour.arc hd hb, he] at g
  dsimp only
  omega

theorem Shift.rank_iff_cycles (K : Type*) [CommRing K] [IsDomain K] [StrongRankCondition K]
    {n : ℕ} {d : Bounds (Labels n)} (hd : Tight d) :
    Module.finrank K (space K n (width d)) = Nat.card {x // Points n d x} ↔
      ∀ B, Canonical n (width d) B → CycleTest d B := by
  rw [rank_iff_packs K hd]
  exact ⟨fun h B b => (h B b).cycle hd b.1.toTree,
    fun h B b => (h B b).packs hd b.1.toTree (base n)⟩

end GraphicCuts

end
end CommutingLifts
