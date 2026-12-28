module
public import CommutingLifts.CommonGraphsTrade
public import CommutingLifts.CommonGraphsNine

/-!
# A two-sided counting obstruction using minimum covers together with width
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
/-- The terms on the right pay for components with a choice of shores,
a nested block, the bow tie of squares, and the exceptional matching. -/
def Large (G : Net V) (s : Finset V) :=
  2 + 2 * G.removed s 2 ≤
    G.freq s (s.card-3) 0 +
      (hot 3 (G.width s 3) + (hit (G.size s) 8 + 6 * hit (G.size s) 3))

theorem Three.card (p : G.Three s a b c) : ({a,b,c} : Finset V).card = 3 := by
  simp [p.ab,p.ac,p.bc]

theorem Three.switch (p : G.Three s a b c) (hr : G.Rank s 3)
    (ht : t ⊆ ({a,b,c} : Finset V)) (hd : ∀ x ∈ t, (G.nb s x).card=1) :
    2 ^ t.card ≤ G.freq s (s.card-3) 0 := by
  rw [← p.card] at hr ⊢
  exact p.basis.switches hr ht hd

theorem Stars.large (p : G.Stars s a b c) (hr : G.Rank s 3) : G.Large s := by
  have sw : 4 ≤ G.freq s (s.card-3) 0 := by
    have hs : ({a,b} : Finset V) ⊆ {a,b,c} := by intro x; simp; tauto
    have he := p.toThree.switch hr hs (by
      intro x hx
      rcases mem_insert.mp hx with rfl|h
      · exact p.ha
      rw [mem_singleton.mp h,p.hb])
    rwa [card_pair p.ab] at he
  unfold Large
  have hc := p.hc
  rcases show (G.nb s c).card = 1 ∨ (G.nb s c).card = 2 ∨ 3 ≤ (G.nb s c).card by omega with h|h|h
  · have he := p.toThree.switch hr (Subset.refl _) (by
      intro x hx
      simp only [mem_insert,mem_singleton] at hx
      rcases hx with rfl|rfl|rfl
      · exact p.ha
      · exact p.hb
      exact h)
    rw [p.toThree.card] at he
    obtain ⟨m,e,_⟩ := p.one h
    rw [m,e,show hit 3 3=1 by rfl]
    omega
  · rw [(p.two h).2.1]
    omega
  rw [(p.many h).2.1]
  omega

theorem Heavy.room (h : G.Heavy s) (hs : 2 ≤ G.freq s (s.card-3) 0) : G.Large s := by
  rw [Large,h.vertices]
  omega

theorem Heavy.single (h : G.Heavy s) (p : G.Three s a b c)
    (hs : G.size s = 8 ∨ 3 ≤ G.width s 3) : G.Large s := by
  have hf := p.basis.covers
  rw [p.card] at hf
  rw [Large,h.vertices]
  rcases hs with e|e
  · rw [e,show hit 8 8=1 by rfl]
    omega
  rw [hot,ite_eq_left e]
  omega

theorem Deck.large (h : G.Deck s) : G.Large s := by
  obtain ⟨a,b,c,p,hp⟩ := h.listed
  cases hp with
  | separate ha hb hc hab hac hbc =>
    exact (Stars.mk p ha hb hc hab hac hbc).large h.rank
  | pair ha hb hbc hac =>
    apply (p.heavy_pair ha hb hbc hac).room
    have he := p.switch (t:={a}) h.rank (by simp) (by simpa using ha)
    simpa using he
  | square ha hb hbc hab =>
    apply (p.heavy_split ha hb.ge (by rw [← hbc,hb]) hab).room
    have he := p.basis.second (u:={b,c}) (subset_insert _ _) (insert_nonempty _ _) (by
      rw [biUnion_insert,singleton_biUnion,← hbc,Finset.union_self,card_pair p.bc,hb])
    rwa [p.card] at he
  | bow ha hb hab hc =>
    have hw : (G.nb s c).card = 4 := by rw [hc,card_union_of_disjoint hab,ha,hb]
    exact (p.heavy_split ha.ge hb.ge (by omega) hab).single p
      (.inl (by rw [p.count',ha,hb,hw]))
  | chain ha hab hbc =>
    apply (p.heavy_nested ha hab hbc).single p
    right
    rw [p.width,inter_eq_left.mpr hab,inter_eq_left.mpr (hab.trans hbc),
      truncate,ite_eq_left ha]
    exact ha

end Net

end CommonGraphs

end
end CommutingLifts
