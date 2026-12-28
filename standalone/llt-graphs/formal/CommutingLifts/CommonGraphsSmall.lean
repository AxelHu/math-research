module
public import CommutingLifts.CommonGraphsLight

/-!
# The separating inequality on seven through nine vertices
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace CommonGraphs

open Equiv Finset Polynomial

namespace Net
open scoped Classical

variable {V : Type} [LinearOrder V] {G : Net V}
variable {s t : Finset V} {u v w : V} {k : ℕ}

variable {a b c : V}
def Small (G : Net V) (s : Finset V) :=
  G.marked s 2 + (23 * hit (G.size s) 3 + 14 * hit (G.size s) 4) ≤
    4 * G.removed s 2 + 2 * G.removed s 3

theorem Heavy.small (h : G.Heavy s) : G.Small s := by
  have := h.size
  have := h.edges
  rw [Small,hit,ite_eq_right (by omega),hit,ite_eq_right (by omega)]
  omega

namespace Stars
variable (p : G.Stars s a b c)
include p

theorem one (h : (G.nb s c).card = 1) :
    G.size s = 3 ∧ G.removed s 2 = 6 ∧ G.removed s 3 = s.card - 6 ∧ G.marked s 2 = 3 := by
  have e : G.size s = 3 := by rw [p.toThree.count',p.ha,p.hb,h]
  rw [p.vertices,p.vertices,p.edges,e]
  simp [fromRoots,hit,p.ha,p.hb,h,Nat.sub_sub]

theorem two (h : (G.nb s c).card = 2) :
    G.size s = 4 ∧ G.removed s 2 = 1 ∧ G.removed s 3 = 6 ∧ G.marked s 2 = 2 := by
  have e : G.size s = 4 := by rw [p.toThree.count',p.ha,p.hb,h]
  rw [p.vertices,p.vertices,p.edges,e]
  simp [fromRoots,hit,p.ha,p.hb,h]

theorem many (h : 3 ≤ (G.nb s c).card) :
    5 ≤ G.size s ∧ G.removed s 2 = 1 ∧ G.marked s 2 = (G.nb s c).card := by
  have e := p.toThree.count'
  rw [p.ha,p.hb] at e
  rw [p.vertices,p.edges]
  simp [fromRoots,hit,p.ha,p.hb,show 5 ≤ G.size s by omega,show G.size s ≠ 2 by omega,
    show G.size s - 1 ≠ 2 by omega,show (G.nb s c).card ≠ 1 by omega,
    show 1 + (G.nb s c).card ≠ 2 by omega]

theorem small (hn : 7 ≤ s.card) (hu : s.card ≤ 9) : G.Small s := by
  unfold Small
  have hp := p.hc
  rcases show (G.nb s c).card = 1 ∨ (G.nb s c).card = 2 ∨ 3 ≤ (G.nb s c).card by omega with h|h|h
  · obtain ⟨e,a',b',c'⟩ := p.one h
    rw [e,a',b',c',show hit 3 3=1 by rfl,show hit 3 4=0 by rfl]
    omega
  · obtain ⟨e,a',b',c'⟩ := p.two h
    rw [e,a',b',c',show hit 4 3=0 by rfl,show hit 4 4=1 by rfl]
  obtain ⟨e,a',c'⟩ := p.many h
  have ht := p.span
  have he := p.toThree.count'
  rw [p.ha,p.hb] at he
  rw [hit,ite_eq_right (by omega),hit,ite_eq_right (by omega)]
  omega

end Stars

theorem Listed.small (h : G.Listed s) (hn : 7 ≤ s.card) (hu : s.card ≤ 9) : G.Small s := by
  obtain ⟨a,b,c,p,hp⟩ := h
  cases hp with
  | separate ha hb hc hab hac hbc =>
    exact (Stars.mk p ha hb hc hab hac hbc).small hn hu
  | pair ha hb hbc hac => exact (p.heavy_pair ha hb hbc hac).small
  | square ha hb hbc hab =>
    exact (p.heavy_split ha hb.ge (by rw [← hbc,hb]) hab).small
  | bow ha hb hab hc =>
    have hw := card_le_card (show G.nb s a ⊆ G.nb s c by rw [hc]; exact subset_union_left)
    exact (p.heavy_split ha.ge hb.ge (by omega) hab).small
  | chain ha hab hbc => exact (p.heavy_nested ha hab hbc).small

end Net

end CommonGraphs

end
end CommutingLifts
