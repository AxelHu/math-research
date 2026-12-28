module
public import CommutingLifts.CommonGraphsSize
public import CommutingLifts.CommonGraphsCover

/-!
# Counts and centres after deleting endpoints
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

theorem edge_drop (e : G.Link s u v) :
    G.size (drop s u v) + G.degree s u + G.degree s v = G.size s + 1 := by
  have hv : v ∈ s.erase u := mem_erase.mpr ⟨e.ne.symm,e.right⟩
  have hd : G.degree (s.erase u) v + 1 = G.degree s v := by
    have he : G.nb (s.erase u) v = (G.nb s v).erase u := by
      ext i; simp [and_assoc]
    unfold degree
    rw [he,card_erase_add_one (G.mem_nb.mpr ⟨e.left,e.symm.edge⟩)]
  have h := G.size_delete hv
  have h' := G.size_delete e.left
  rw [show drop s u v = (s.erase u).erase v by ext; simp; tauto]
  omega

omit [LinearOrder V] in
theorem degree_positive (h : G.Link s u v) : 1 ≤ G.degree s u :=
  card_pos.mpr ⟨v,G.mem_nb.mpr ⟨h.right,h.edge⟩⟩

omit [LinearOrder V] in
theorem exists_neighbour (hu : u ∈ s) (h : 0 < G.degree s u) :
    ∃ v, G.Link s u v := by
  obtain ⟨v,hv⟩ := card_pos.mp h
  exact ⟨v,hu,(G.mem_nb.mp hv).1,(G.mem_nb.mp hv).2⟩

theorem size_zero (G : Net V) (s : Finset V) : G.size s = 0 ↔ G.Clean s := by
  rw [show G.size s = 0 ↔ G.size s + G.size s = 0 by omega,← degree_sum]
  constructor
  · intro he x y e
    have := single_le_sum (s:=s) (f:=G.degree s)
      (fun _ _ => Nat.zero_le _) e.left
    have := degree_positive e
    omega
  intro h
  apply sum_eq_zero
  intro i hi
  by_contra! hn
  obtain ⟨v,hv⟩ := exists_neighbour hi (Nat.pos_of_ne_zero hn)
  exact h hv

theorem Basis.after (h : G.Basis s t) (u v : V) :
    G.Basis (drop s u v) (drop t u v) := by
  refine ⟨?_,h.cover.restrict _ _,?_⟩
  · exact fun _ hx => in_drop.mpr ⟨h.sub (in_drop.mp hx).1,(in_drop.mp hx).2⟩
  exact fun _ _ e => h.clean (e.mono drop_sub)

theorem Basis.without (h : G.Basis s t) (hu : u ∈ t) (e : G.Link s u v) :
    G.Basis (drop s u v) (t.erase u) := by
  convert h.after u v using 1
  ext i
  have hv := (h.lossless e).mp hu
  simp only [mem_erase,in_drop]
  exact ⟨fun p => ⟨p.2,p.1,fun eq => hv (eq ▸ p.2)⟩,fun p => ⟨p.2.1,p.1⟩⟩

theorem Basis.active (h : G.Basis s t) (hr : G.Rank s t.card)
    (hu : u ∈ t) : 0 < G.degree s u := by
  by_contra! hn
  have hc : G.Cover s (t.erase u) := by
    intro x y e
    have hx : x ≠ u := by rintro rfl; have := degree_positive e; omega
    have hy : y ≠ u := by rintro rfl; have := degree_positive e.symm; omega
    rcases h.cover e with a|a
    · exact Or.inl (mem_erase.mpr ⟨hx,a⟩)
    exact Or.inr (mem_erase.mpr ⟨hy,a⟩)
  exact (not_lt_of_ge (hc.lower hr)) (card_erase_lt_of_mem hu)

theorem Basis.only_leaf (h : G.Basis s t) (hr : G.Rank s t.card)
    (hu : u ∈ t) (hd : G.degree s u = 1) (hw : w ∈ t) (hne : w ≠ u) :
    Disjoint (G.nb s u) (G.nb s w) := by
  rw [Finset.disjoint_left]
  intro v a b
  have e : G.Link s w v := ⟨h.sub hw,(G.mem_nb.mp b).1,(G.mem_nb.mp b).2⟩
  have hcard := card_erase_add_one hw
  rw [← hcard] at hr
  have hn := (h.without hw e).active (hr.after e) (mem_erase.mpr ⟨hne.symm,hu⟩)
  obtain ⟨x,hx⟩ := card_eq_one.mp (show (G.nb s u).card=1 from hd)
  rw [hx,mem_singleton] at a
  subst x
  obtain ⟨i,hi⟩ := card_pos.mp hn
  simp [drop,nb_diff,hx] at hi
  exact hi.2.2 hi.1

theorem nb_remove_centre (h : G.Basis s t) (hu : u ∈ t) (hw : w ∈ t) (v : V) :
    G.nb (drop s u v) w = (G.nb s w).erase v := by
  have hn : u ∉ G.nb s w := fun e => h.outside hw e hu
  rw [drop,nb_diff]
  ext i
  simp only [mem_sdiff,mem_insert,mem_singleton,mem_erase,not_or]
  exact ⟨fun a => ⟨a.2.2,a.1⟩,fun a => ⟨a.2,fun e => hn (e ▸ a.2),a.1⟩⟩

end Net

end CommonGraphs

end
end CommutingLifts
