module
public import CommutingLifts.CommonGraphsThree

/-!
# The five neighbourhood patterns in the three-centre case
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

/-- Neighbourhoods in the order used for counting. The three cases
with more than one nontrivial component put an isolated star first. -/
inductive Pattern (A B C : Finset V) : Prop
  | separate : A.card = 1 → B.card = 1 → 1 ≤ C.card →
      Disjoint A B → Disjoint A C → Disjoint B C → Pattern A B C
  | pair : A.card = 1 → 2 ≤ B.card → B ⊆ C → Disjoint A C → Pattern A B C
  | square : 2 ≤ A.card → B.card = 2 → B = C → Disjoint A B → Pattern A B C
  | bow : A.card = 2 → B.card = 2 → Disjoint A B → C = A ∪ B → Pattern A B C
  | chain : 3 ≤ A.card → A ⊆ B → B ⊆ C → Pattern A B C

def Listed (G : Net V) (s : Finset V) : Prop :=
  ∃ a b c, G.Three s a b c ∧ Pattern (G.nb s a) (G.nb s b) (G.nb s c)

variable {A B C : Finset V} {a b c : V}

theorem apart_erase (h : Disjoint A B) (hv : v ∈ A) : B.erase v = B :=
  erase_eq_of_notMem (Finset.disjoint_left.mp h hv)

omit [LinearOrder V] in
theorem meet_exists (h : ¬Disjoint A B) : ∃ v ∈ A, v ∈ B := by
  by_contra! hn
  exact h (Finset.disjoint_left.mpr hn)

omit [LinearOrder V] in
theorem Allowed.forced_single (h : Allowed B C) (hb : 1 ≤ B.card) (hc : 1 ≤ C.card)
    (hd : Disjoint B C) : B.card = 1 ∨ C.card = 1 := by
  rcases h with h|⟨_,_,h⟩
  · exact h.2
  rcases h with h|h
  · obtain ⟨x,hx⟩ := card_pos.mp hb
    exact (Finset.disjoint_left.mp hd hx (h hx)).elim
  obtain ⟨x,hx⟩ := card_pos.mp hc
  exact (Finset.disjoint_left.mp hd (h hx) hx).elim

omit [LinearOrder V] in
theorem Allowed.with_big (h : Allowed B C) (hb : 2 ≤ B.card) (hd : Disjoint B C) :
    C.card = 1 := by
  have hu := h
  rcases hu with ⟨_,h⟩|⟨_,hc,_⟩
  · omega
  have := h.forced_single (by omega) (by omega) hd
  omega

namespace Three

theorem turn (p : G.Three s a b c) : G.Three s a c b := p.flip.rotate

theorem alone_ordered (p : G.Three s a b c) (h : G.Deck s)
    (ab : Disjoint (G.nb s a) (G.nb s b)) (ac : Disjoint (G.nb s a) (G.nb s c))
    (hb : 2 ≤ (G.nb s b).card) (hbc : G.nb s b ⊆ G.nb s c) :
    G.Listed s := by
  by_cases ha : (G.nb s a).card = 1
  · exact ⟨a,b,c,p,.pair ha hb hbc ac⟩
  have ha' : 2 ≤ (G.nb s a).card := by have := p.active h.rank; omega
  obtain ⟨x,hx⟩ := card_pos.mp (p.rotate.active h.rank)
  have hc := p.rotate.test h hx
  rw [apart_erase ab.symm hx] at hc
  have hs := hc.symm.with_big ha' (ac.mono_right (erase_subset _ _))
  have hh := card_erase_add_one (hbc hx)
  have hd := card_le_card hbc
  have he := Finset.eq_of_subset_of_card_le hbc (by omega)
  exact ⟨a,b,c,p,.square ha' (by omega) he ab⟩

theorem alone (p : G.Three s a b c) (h : G.Deck s)
    (ab : Disjoint (G.nb s a) (G.nb s b)) (ac : Disjoint (G.nb s a) (G.nb s c)) :
    G.Listed s := by
  obtain ⟨x,hx⟩ := card_pos.mp (p.active h.rank)
  have hb := p.test h hx
  rw [apart_erase ab hx,apart_erase ac hx] at hb
  rcases hb with ⟨hd,hb|hc⟩|⟨hb,hc,hbc|hcb⟩
  · obtain ⟨y,hy⟩ := card_pos.mp (p.rotate.active h.rank)
    have hy' := p.rotate.test h hy
    rw [apart_erase hd hy,apart_erase ab.symm hy] at hy'
    rcases hy'.forced_single (p.rotate.rotate.active h.rank) (p.active h.rank) ac.symm with hc|ha
    · exact ⟨b,c,a,p.rotate,.separate hb hc (p.active h.rank) hd ab.symm ac.symm⟩
    exact ⟨a,b,c,p,.separate ha hb (p.rotate.rotate.active h.rank) ab ac hd⟩
  · obtain ⟨y,hy⟩ := card_pos.mp (p.rotate.rotate.active h.rank)
    have hy' := p.rotate.rotate.test h hy
    rw [apart_erase ac.symm hy,apart_erase hd.symm hy] at hy'
    rcases hy'.forced_single (p.active h.rank) (p.rotate.active h.rank) ab with ha|hb
    · exact ⟨a,c,b,p.turn,.separate ha hc (p.rotate.active h.rank) ac ab hd.symm⟩
    exact ⟨b,c,a,p.rotate,.separate hb hc (p.active h.rank) hd ab.symm ac.symm⟩
  · exact p.alone_ordered h ab ac hb hbc
  exact p.turn.alone_ordered h ac ab hc hcb

end Three

end Net

end CommonGraphs

end
end CommutingLifts
