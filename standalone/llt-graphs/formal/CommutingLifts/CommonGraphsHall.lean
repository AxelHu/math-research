module
public import CommutingLifts.CommonGraphsCover
public import Mathlib.Combinatorics.Hall.Finite

/-!
# An independent minimum cover in a bipartite equimatchable graph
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

theorem Minimum.external (h : G.Minimum s t) {c : V → Bool} (hc : G.Colour s c)
    (a : Finset V) (ha : a ⊆ t) : a.card ≤ (a.biUnion (G.nb (s \ t))).card := by
  let f := fun b => a.filter fun i => c i = b
  have sub (b : Bool) : f b ⊆ t := Subset.trans (filter_subset _ _) ha
  have clean (b : Bool) : G.Clean (f b) := by
    intro x y e
    exact hc (e.mono ((sub b).trans h.sub)) (((mem_filter.mp e.left).2).trans
      (mem_filter.mp e.right).2.symm)
  have ha' : f false ∪ f true = a := by
    ext i
    by_cases hi : c i = true <;> simp [f,hi]
  let W := fun b => (f b).biUnion (G.nb (s \ t))
  have hd : Disjoint (W false) (W true) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨u,hu,ux⟩ := mem_biUnion.mp hx
    obtain ⟨v,hv,vx⟩ := mem_biUnion.mp hx'
    have p := hc (show G.Link s u x from
      ⟨h.sub (sub false hu),(mem_sdiff.mp (G.mem_nb.mp ux).1).1,(G.mem_nb.mp ux).2⟩)
    have q := hc (show G.Link s v x from
      ⟨h.sub (sub true hv),(mem_sdiff.mp (G.mem_nb.mp vx).1).1,(G.mem_nb.mp vx).2⟩)
    rw [(mem_filter.mp hu).2] at p
    rw [(mem_filter.mp hv).2] at q
    cases eq : c x
    · exact p eq.symm
    · exact q eq.symm
  rw [← ha',union_biUnion,card_union_of_disjoint hd]
  exact (card_union_le _ _).trans (Nat.add_le_add (h.exchange _ (sub false) (clean false))
    (h.exchange _ (sub true) (clean true)))

theorem Rank.cover_of_colour (h : G.Rank s k) {c : V → Bool} (hc : G.Colour s c) :
    ∃ t : Finset V, t.card = k ∧ G.Basis s t := by
  obtain ⟨t,ht⟩ := minimum G s
  let f : ↥t → Finset V := fun i => G.nb (s \ t) i
  have hh (I : Finset (↥t)) : I.card ≤ (I.biUnion f).card := by
    let a := I.image (fun x => x.val)
    have ha : a ⊆ t := by
      intro x hx
      obtain ⟨y,_,rfl⟩ := mem_image.mp hx
      exact y.property
    have he : a.card = I.card := card_image_of_injective I Subtype.val_injective
    have hb : a.biUnion (G.nb (s \ t)) = I.biUnion f := by
      ext x
      simp only [a,f,mem_biUnion,mem_image]
      constructor
      · rintro ⟨_,⟨y,hy,rfl⟩,hx⟩
        exact ⟨y,hy,hx⟩
      rintro ⟨y,hy,hx⟩
      exact ⟨y.val,⟨y,hy,rfl⟩,hx⟩
    rw [← hb,← he]
    exact ht.external hc a ha
  obtain ⟨b,hb,he⟩ := (all_card_le_biUnion_card_iff_existsInjective' f).mp hh
  have p (x : ↥t) := G.mem_nb.mp (he x)
  have hp := h.packing (I := univ) (a := fun x : ↥t => x.val) Subtype.val_injective hb
    (fun i j h => (mem_sdiff.mp (p j).1).2 (h ▸ i.property))
    (fun i _ => ⟨ht.sub i.property,(mem_sdiff.mp (p i).1).1,(p i).2⟩)
  have hm : t.card ≤ k := by simpa using hp
  exact ⟨t,hm.antisymm (ht.cover.lower h),h.optimal ht.cover ht.sub hm⟩

end Net

end CommonGraphs

end
end CommutingLifts
