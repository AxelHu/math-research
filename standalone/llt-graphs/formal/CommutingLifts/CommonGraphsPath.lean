module
public import CommutingLifts.CommonGraphsTwo

/-!
# Paths in a rigid graph with two centres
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

variable {a b c d e : V}

theorem Rank.vertices (h : G.Rank s k)
    (ht : ∀ ⦃x y⦄, G.Link s x y → x ∈ t) : 2*k ≤ t.card := by
  induction k generalizing s t with
  | zero => simp
  | succ k ih =>
    obtain ⟨x,y,e⟩ := h.edge
    have e' : G.Link t x y := ⟨ht e,ht e.symm,e.edge⟩
    have hm : 2*k ≤ (drop t x y).card := by
      refine ih (h.after e) ?_
      intro u v p
      exact in_drop.mpr ⟨ht (p.mono drop_sub),(in_drop.mp p.left).2⟩
    have := e'.drop_card
    omega

omit [LinearOrder V] in
theorem Allowed.nested {X Y : Finset V} (h : Allowed X Y) {x : V}
    (hx : x ∈ X) (hy : x ∈ Y) :
    2 ≤ X.card ∧ 2 ≤ Y.card ∧ (X ⊆ Y ∨ Y ⊆ X) := by
  rcases h with h|h
  · exact (Finset.disjoint_left.mp h.1 hx hy).elim
  exact h

omit [LinearOrder V] in
theorem Allowed.extra {X Y : Finset V} (h : Allowed X Y) {x : V}
    (hx : x ∈ X) (hy : x ∈ Y) :
    ∃ y, y ≠ x ∧ y ∈ X ∧ y ∈ Y := by
  have hc {Z : Finset V} (hz : 2 ≤ Z.card) :
      ∃ y, y ≠ x ∧ y ∈ Z := by
    by_contra! hn
    have hu : Z ⊆ {x} := by
      intro y hy
      exact mem_singleton.mpr (Classical.byContradiction fun he => hn y he hy)
    have := card_le_card hu
    rw [card_singleton] at this
    omega
  obtain ⟨hx',hy',hp⟩ := h.nested hx hy
  rcases hp with hp|hp
  · obtain ⟨z,hz,hz'⟩ := hc hx'
    exact ⟨z,hz,hz',hp hz'⟩
  obtain ⟨z,hz,hz'⟩ := hc hy'
  exact ⟨z,hz,hp hz',hz'⟩

theorem Two.change {x y : V} (p : G.Two s x y) (h : a ≠ b)
    (ha : a ∈ ({x,y} : Finset V)) (hb : b ∈ ({x,y} : Finset V)) :
    G.Two s a b := by
  have hsub : ({a,b} : Finset V) ⊆ {x,y} := by
    intro i hi
    rcases mem_insert.mp hi with rfl|hi
    · exact ha
    rw [mem_singleton] at hi; subst i; exact hb
  have he := Finset.eq_of_subset_of_card_le hsub (by rw [card_pair h,card_pair p.ne])
  exact ⟨h,he.symm ▸ p.basis⟩

theorem Rigid.path (p : G.Rigid s) (ab : G.Link s a b) (bc : G.Link s b c)
    (cd : G.Link s c d) (ac : a ≠ c) (bd : b ≠ d) :
    G.Two s a c ∨ G.Two s b d := by
  obtain ⟨x,y,q⟩ := p.exists_pair
  rcases q.basis.cover ab with h|h
  · exact Or.inl (q.change ac h ((q.basis.lossless bc.symm).mpr
      ((q.basis.lossless ab).mp h)))
  exact Or.inr (q.change bd h ((q.basis.lossless cd.symm).mpr
    ((q.basis.lossless bc).mp h)))

theorem Rigid.no_long_path (p : G.Rigid s) (ab : G.Link s a b) (bc : G.Link s b c)
    (cd : G.Link s c d) (de : G.Link s d e)
    (ac : a ≠ c) (bd : b ≠ d) (ce : c ≠ e) (ae : a ≠ e) (ha : a ≠ d)
    (ad : ¬G.Adj a d) (be : ¬G.Adj b e) : False := by
  rcases p.path ab bc cd ac bd with q|q
  · have h := q.hits de
    exact h.elim (fun h => ha h.symm) (by
      rintro (h|h|h)
      · exact cd.ne h.symm
      · exact ae h.symm
      exact ce h.symm)
  have ht := ((p.every q).nested
    (G.mem_nb.mpr ⟨bc.right,bc.edge⟩) (G.mem_nb.mpr ⟨cd.left,cd.symm.edge⟩)).2.2
  rcases ht with h|h
  · exact ad (G.flip (G.mem_nb.mp (h (G.mem_nb.mpr ⟨ab.left,ab.symm.edge⟩))).2)
  exact be (G.mem_nb.mp (h (G.mem_nb.mpr ⟨de.right,de.edge⟩))).2

end Net

end CommonGraphs

end
end CommutingLifts
