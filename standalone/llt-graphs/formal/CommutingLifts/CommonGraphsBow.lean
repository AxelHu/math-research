module
public import CommutingLifts.CommonGraphsPattern

/-!
# The two squares meeting in one vertex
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

variable {A B C : Finset V} {a b c : V}

omit [LinearOrder V] in
theorem Allowed.force_sub (h : Allowed A B) (ha : A.card=2) (hx : v ∈ A)
    (hy : v ∈ B) : A ⊆ B := by
  obtain ⟨_,hb,hs|hs⟩ := h.nested hx hy
  · exact hs
  exact (Finset.eq_of_subset_of_card_le hs (by omega)).symm.subset

omit [LinearOrder V] in
theorem Allowed.force_apart (h : Allowed A B) (ha : A.card=1) : Disjoint A B := by
  rcases h with h|h
  · exact h.1
  have := h.1
  omega

omit [LinearOrder V] in
theorem extra_vertex {A : Finset V} (h : 2 ≤ A.card) (v : V) : ∃ w ∈ A, w ≠ v := by
  by_contra! hn
  have ha : A ⊆ {v} := fun w hw => mem_singleton.mpr (hn w hw)
  have := card_le_card ha
  rw [card_singleton] at this
  omega

namespace Three

theorem light (p : G.Three s a b c) (h : G.Deck s) (ha : (G.nb s a).card = 1) :
    Disjoint (G.nb s a) (G.nb s b) :=
  p.basis.only_leaf (by simpa [p.ab,p.ac,p.bc] using h.rank)
    (by simp) ha (by simp) p.ab.symm

theorem large_of_joint (p : G.Three s a b c) (h : G.Deck s)
    (hab : ¬Disjoint (G.nb s a) (G.nb s b)) : 2 ≤ (G.nb s a).card := by
  have := p.active h.rank
  by_contra! hn
  exact hab (p.light h (by omega))

theorem degree_two (p : G.Three s a b c) (h : G.Deck s)
    (ha : (G.nb s a).card = 2) (hab : ¬Disjoint (G.nb s a) (G.nb s b)) :
    Disjoint (G.nb s a) (G.nb s c) ∧ G.nb s a ⊆ G.nb s b := by
  obtain ⟨v,hv,hv'⟩ := meet_exists hab
  have dis := (p.rotate.test h hv').symm.force_apart
    (by have := card_erase_add_one hv;omega)
  have hdis : Disjoint (G.nb s a) (G.nb s c) := by
    by_contra hn
    obtain ⟨w,hw,hw'⟩ := meet_exists hn
    have we : w = v := by
      by_contra e
      exact Finset.disjoint_left.mp dis (mem_erase.mpr ⟨e,hw⟩) (mem_erase.mpr ⟨e,hw'⟩)
    subst w
    have hb := p.flip.large_of_joint h (fun d => hab d.symm)
    obtain ⟨u,hu,hu'⟩ := extra_vertex hb v
    have q := (p.rotate.test h hu).symm
    have q' := q.nested (mem_erase.mpr ⟨hu'.symm,hv⟩) (mem_erase.mpr ⟨hu'.symm,hw'⟩)
    have e : (G.nb s a).erase u = G.nb s a := by
      apply erase_eq_of_notMem
      intro hh
      have := card_erase_add_one hh
      have := q'.1
      omega
    rw [e] at q
    have sub := q.force_sub ha hv (mem_erase.mpr ⟨hu'.symm,hw'⟩)
    obtain ⟨z,hz,hz'⟩ := extra_vertex (le_of_eq ha.symm) v
    exact Finset.disjoint_left.mp dis (mem_erase.mpr ⟨hz',hz⟩)
      (mem_erase.mpr ⟨hz',(mem_erase.mp (sub hz)).2⟩)
  refine ⟨hdis,?_⟩
  obtain ⟨u,hu⟩ := card_pos.mp (p.rotate.rotate.active h.rank)
  have q := p.rotate.rotate.test h hu
  have he := apart_erase hdis.symm hu
  rw [he] at q
  have hvu : v ≠ u := fun e => Finset.disjoint_left.mp hdis hv (e.symm ▸ hu)
  exact (q.force_sub ha hv (mem_erase.mpr ⟨hvu,hv'⟩)).trans (erase_subset _ _)

theorem bow (p : G.Three s a b c) (h : G.Deck s)
    (ha : (G.nb s a).card=2) (hab : ¬Disjoint (G.nb s a) (G.nb s b)) :
    G.Listed s := by
  obtain ⟨hd,hsub⟩ := p.degree_two h ha hab
  by_cases he : Disjoint (G.nb s c) (G.nb s b)
  · exact p.rotate.rotate.alone h hd.symm he
  obtain ⟨v,hv,hv'⟩ := meet_exists he
  have hc : (G.nb s c).card = 2 := by
    have hp := p.rotate.test h hv'
    rw [apart_erase hd.symm hv] at hp
    have hh := hp.symm.with_big (le_of_eq ha.symm) (hd.mono_right (erase_subset _ _))
    have := card_erase_add_one hv
    omega
  have hcb := (p.rotate.rotate.turn.degree_two h hc he).2
  have sub : G.nb s b ⊆ G.nb s a ∪ G.nb s c := by
    intro x hx
    by_contra hno
    rw [mem_union,not_or] at hno
    have hp := p.rotate.test h hx
    rw [erase_eq_of_notMem hno.1,erase_eq_of_notMem hno.2] at hp
    have := hp.with_big (le_of_eq hc.symm) hd.symm
    omega
  exact ⟨a,c,b,p.turn,.bow ha hc hd (Subset.antisymm sub (union_subset hsub hcb))⟩

end Three

end Net

end CommonGraphs

end
end CommutingLifts
