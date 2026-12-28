module
public import CommutingLifts.CumulantsSlots

/-!
# Packing all minimum inversions, including after a horizontal deletion
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants
namespace Grid
open ColorTable

variable {V C T : Type*} [LinearOrder V] [LinearOrder C] [LinearOrder T] (g : Grid V C T)

open scoped Classical

/-- At most one missing horizontal adjacency. -/
structure Cut (d : V → V → Prop) : Prop where
  horizontal : ∀ u v, d u v → g.Horiz u v
  single : ∀ u v a b, d u v → d a b → u = a

theorem intact : g.Cut (fun _ _ => False) := ⟨by simp, by simp⟩

theorem missing {u v : V} (h : g.Horiz u v) :
    g.Cut (fun a b => a = u ∧ b = v) := by
  constructor
  · rintro a b ⟨rfl,rfl⟩
    exact h
  · grind

variable {p : Pairs C} {d : V → V → Prop}

def Before (d : V → V → Prop) (p : Pairs C) (u : V) :=
  ∃ a b, d a b ∧ g.Step p a b ∧ g.pos p u < g.pos p a

theorem same {a b u v : V} (h : g.Step p a b) (hu : g.On p u) (hv : g.On p v)
    (ht : g.tag a = g.tag b) : g.tag u = g.tag v := by
  have := g.options h
  unfold tag at ht ⊢
  unfold On at hu hv
  grind

theorem marked {u v : V} (hd : g.Cut d) (h : g.level v < g.level u) :
    ¬d u v := fun e => (not_lt.mpr (g.canonical.horiz _ _ (hd.horizontal _ _ e))) h

/-- Pair an inversion with its successor, except before a deleted edge,
where it is paired with its predecessor. The decision is monotone. -/
theorem pack_one (hd : g.Cut d) (i : g.Mark p) :
    ∃ a b c, g.Step p a b ∧ g.Step p b c ∧ ¬d a b ∧ ¬d b c ∧
      g.pos p a = g.pos p i.val.1 - if g.Before d p i.val.1 then 1 else 0 := by
  obtain ⟨h,hi⟩ := i.property
  have hn := g.marked hd hi
  by_cases hcut : g.Before d p i.val.1
  · rw [ite_eq_left hcut]
    obtain ⟨r,s,hrs,hs,hpos⟩ := hcut
    obtain ⟨a,ha⟩ := g.precede h hi
      (g.same hs h.2.1 h.2.2 (hd.horizontal _ _ hrs).1)
    have := g.next ha
    refine ⟨a,_,_,ha,h,?_,hn,by omega⟩
    intro ha'
    have he := hd.single _ _ _ _ ha' hrs
    rw [he] at this
    omega
  · rw [ite_eq_right hcut]
    obtain ⟨c,hc⟩ := g.follow h hi
    refine ⟨_,_,c,h,hc,hn,?_,by omega⟩
    exact fun e => hcut ⟨_,_,e,hc,by rw [g.next h]; omega⟩

structure Packing (p : Pairs C) (d : V → V → Prop) where
  a : g.Mark p → V
  b : g.Mark p → V
  c : g.Mark p → V
  ab : ∀ i, g.Step p (a i) (b i)
  bc : ∀ i, g.Step p (b i) (c i)
  first : ∀ i, ¬d (a i) (b i)
  last : ∀ i, ¬d (b i) (c i)
  start : ∀ i, g.pos p (a i) =
    g.pos p i.val.1 - if g.Before d p i.val.1 then 1 else 0

def packing (hd : g.Cut d) (p : Pairs C) : g.Packing p d := by
  choose a b c h using g.pack_one (p := p) hd
  exact ⟨a,b,c,fun i => (h i).1, fun i => (h i).2.1, fun i => (h i).2.2.1,
    fun i => (h i).2.2.2.1, fun i => (h i).2.2.2.2⟩

namespace Packing
variable {g} (P : g.Packing p d)

def src (e : g.Mark p × Bool) : V := if e.2 then P.a e.1 else P.b e.1
def dst (e : g.Mark p × Bool) : V := if e.2 then P.b e.1 else P.c e.1

theorem step (e) : g.Step p (P.src e) (P.dst e) ∧ ¬d (P.src e) (P.dst e) := by
  rcases e with ⟨i,_|_⟩
  · exact ⟨P.bc i, P.last i⟩
  · exact ⟨P.ab i, P.first i⟩

theorem pos_src (e) :
    g.pos p (P.src e) = g.pos p (P.a e.1) + if e.2 then 0 else 1 := by
  rcases e with ⟨i,_|_⟩
  · exact g.next (P.ab i)
  · exact (add_zero _).symm

theorem ordered (e f : g.Mark p × Bool)
    (hle : g.pos p e.1.val.1 < g.pos p f.1.val.1) :
    g.pos p (P.src e) < g.pos p (P.src f) := by
  have hs := g.spacing _ _ hle
  have hm : g.Before d p f.1.val.1 → g.Before d p e.1.val.1 := by
    rintro ⟨r,s,h,k,t⟩
    exact ⟨r,s,h,k,lt_trans hle t⟩
  rw [P.pos_src e,P.pos_src f,P.start,P.start]
  split_ifs <;> first | omega | grind

theorem distinct : Function.Injective P.src := by
  intro e f he
  rcases lt_trichotomy (g.pos p e.1.val.1) (g.pos p f.1.val.1) with h|h|h
  · have := P.ordered e f h
    rw [he] at this
    exact (lt_irrefl _ this).elim
  · have hi := g.marks_eq _ _ h
    refine Prod.ext hi ?_
    have hpos := congrArg (g.pos p) he
    rw [P.pos_src e,P.pos_src f,hi] at hpos
    cases h₁ : e.2 <;> cases h₂ : f.2 <;> simp [h₁,h₂] at hpos ⊢
  · have := P.ordered f e h
    rw [he] at this
    exact (lt_irrefl _ this).elim

variable [Fintype V] {L : Type*} [LinearOrder L]

include P in
theorem minimum {w : V → L} (hw : ∀ u v, g.Vert u v → w v < w u) :
    Fintype.card (g.Mark p) ≤ Fintype.card (g.Hits p w) := by
  have pick (i : g.Mark p) : ∃ t : Bool,
      w (P.dst (i,t)) < w (P.src (i,t)) := by
    have lt := hw _ _ (g.two (P.ab i) (P.bc i))
    rcases lt_or_ge (w (P.b i)) (w (P.a i)) with h|h
    · exact ⟨true,h⟩
    · exact ⟨false,lt_of_lt_of_le lt h⟩
  choose t ht using pick
  refine Fintype.card_le_of_injective (fun i =>
    (⟨(P.src (i,t i),P.dst (i,t i)),(P.step _).1,ht i⟩ : g.Hits p w)) ?_
  intro i j h
  exact congrArg Prod.fst (P.distinct (show P.src (i,t i) = P.src (j,t j) from
    congrArg (fun k : g.Hits p w => k.val.1) h))

end Packing
end Grid

end Cumulants

end
end CommutingLifts
