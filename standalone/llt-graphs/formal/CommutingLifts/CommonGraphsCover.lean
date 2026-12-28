module
public import CommutingLifts.CommonGraphsNet

/-!
# Covers and disjoint edges bound the common size of maximal matchings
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

theorem Cover.lower (h : G.Rank s k) (ht : G.Cover s t) : k ≤ t.card := by
  induction k generalizing s t with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    obtain ⟨u,v,e⟩ := h.edge
    have hk := ih (h.after e) (ht.restrict u v)
    suffices (drop t u v).card < t.card by omega
    apply card_lt_card
    refine ⟨drop_sub,?_⟩
    intro hn
    rcases ht e with a|a
    · exact (in_drop.mp (hn a)).2.1 rfl
    exact (in_drop.mp (hn a)).2.2 rfl

theorem Rank.optimal (h : G.Rank s k) (ht : G.Cover s t)
    (hs : t ⊆ s) (hc : t.card ≤ k) : G.Basis s t := by
  refine ⟨hs,ht,?_⟩
  intro x y e
  cases k with
  | zero =>
    rw [Rank] at h
    exact h (e.mono hs)
  | succ k =>
    have ha := (ht.restrict x y).lower (h.after (e.mono hs))
    have hb := e.drop_card
    omega

theorem Rank.packing {ι : Type} {I : Finset ι} {a b : ι → V}
    (h : G.Rank s k) (ha : Function.Injective a) (hb : Function.Injective b)
    (hab : ∀ i j, a i ≠ b j) (he : ∀ i ∈ I, G.Link s (a i) (b i)) :
    I.card ≤ k := by
  induction k generalizing I s with
  | zero =>
    rw [Rank] at h
    by_contra! hh
    obtain ⟨i,hi⟩ := card_pos.mp hh
    exact h (he i hi)
  | succ k ih =>
    by_cases hi : I.Nonempty
    · obtain ⟨i,hi⟩ := hi
      have hd := h.after (he i hi)
      have hle : (I.erase i).card ≤ k := by
        apply ih hd
        intro j hj
        obtain ⟨hne,hj⟩ := mem_erase.mp hj
        have e := he j hj
        exact ⟨in_drop.mpr ⟨e.left,ha.ne hne,hab j i⟩,
          in_drop.mpr ⟨e.right,(hab i j).symm,hb.ne hne⟩,e.edge⟩
      have hcard := card_erase_add_one hi
      omega
    simp [not_nonempty_iff_eq_empty.mp hi]

/-- Every edge has opposite colours. -/
def Colour (G : Net V) (s : Finset V) (c : V → Bool) : Prop :=
  ∀ ⦃x y⦄, G.Link s x y → c x ≠ c y

/-- A minimum cover. -/
structure Minimum (G : Net V) (s t : Finset V) : Prop where
  sub : t ⊆ s
  cover : G.Cover s t
  least : ∀ {w : Finset V}, w ⊆ s → G.Cover s w → t.card ≤ w.card

omit [LinearOrder V] in
theorem minimum (G : Net V) (s : Finset V) : ∃ t, G.Minimum s t := by
  let Q := s.powerset.filter (G.Cover s)
  have h : s ∈ Q := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),
    fun _ _ e => Or.inl e.left⟩
  obtain ⟨t,ht,hm⟩ := Q.exists_min_image card ⟨s,h⟩
  exact ⟨t,mem_powerset.mp (mem_filter.mp ht).1,(mem_filter.mp ht).2,
    fun {_} hs he => hm _ (mem_filter.mpr ⟨mem_powerset.mpr hs,he⟩)⟩

/-- Exchanging part of one shore of the cover for its external
neighbours proves Hall's inequalities on that shore. -/
theorem Minimum.exchange (h : G.Minimum s t) (a : Finset V)
    (ht : a ⊆ t) (hc : G.Clean a) :
    a.card ≤ (a.biUnion (G.nb (s \ t))).card := by
  let W := a.biUnion (G.nb (s \ t))
  have hw : W ⊆ s := by
    intro x hx
    obtain ⟨y,_,hy⟩ := mem_biUnion.mp hx
    exact (mem_sdiff.mp (G.mem_nb.mp hy).1).1
  have hb {x y : V} (e : G.Link s x y) (hx : x ∈ t) :
      x ∈ (t \ a) ∪ W ∨ y ∈ (t \ a) ∪ W := by
    by_cases hxa : x ∈ a
    · right
      by_cases hyt : y ∈ t
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hyt,fun hya => hc ⟨hxa,hya,e.edge⟩⟩)
      exact mem_union_right _ (mem_biUnion.mpr ⟨x,hxa,
        G.mem_nb.mpr ⟨mem_sdiff.mpr ⟨e.right,hyt⟩,e.edge⟩⟩)
    exact Or.inl (mem_union_left _ (mem_sdiff.mpr ⟨hx,hxa⟩))
  have hcov : G.Cover s ((t \ a) ∪ W) := by
    intro x y e
    rcases h.cover e with hx|hy
    · exact hb e hx
    exact (hb e.symm hy).symm
  have hle := (h.least (union_subset (Subset.trans sdiff_subset h.sub) hw)
    hcov).trans (card_union_le _ _)
  have hj := card_le_card ht
  rw [card_sdiff_of_subset ht] at hle
  change a.card ≤ W.card
  omega

end Net

end CommonGraphs

end
end CommutingLifts
