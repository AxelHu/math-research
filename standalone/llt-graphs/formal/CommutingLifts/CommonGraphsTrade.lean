module
public import CommutingLifts.CommonGraphsConstraints

/-!
# Counting distinct minimum covers by exchanging sets of centres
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

/-- An exchange is tight when its new neighbours and the surrendered
vertices are equinumerous. We count complements of the new covers. -/
def reserve (G : Net V) (s t u : Finset V) :=
  ((s \ t) \ u.biUnion (G.nb s)) ∪ u

namespace Basis
variable (h : G.Basis s t) {u : Finset V}
include h

omit h in
theorem returns (hu : u ⊆ t) : G.reserve s t u ∩ t = u := by
  ext x
  simp only [reserve,mem_inter,mem_union,mem_sdiff]
  exact ⟨fun e => e.1.resolve_left (fun f => f.1.2 e.2),fun e => ⟨Or.inr e,hu e⟩⟩

theorem exchange (hu : u ⊆ t) (he : (u.biUnion (G.nb s)).card = u.card) :
    G.reserve s t u ∈ G.blocks s (s.card-t.card) 0 := by
  have hs : G.reserve s t u ⊆ s :=
    union_subset (sdiff_subset.trans sdiff_subset) (hu.trans h.sub)
  refine in_blocks.mpr ⟨hs,?_,(G.size_zero _).mpr ?_⟩
  · have hd : Disjoint ((s \ t) \ u.biUnion (G.nb s)) u :=
      Finset.disjoint_left.mpr fun x hx hx' => (mem_sdiff.mp (mem_sdiff.mp hx).1).2 (hu hx')
    have ht : u.biUnion (G.nb s) ⊆ s \ t := by
      intro x hx
      obtain ⟨y,hy,he⟩ := mem_biUnion.mp hx
      exact mem_sdiff.mpr ⟨G.nb_sub he,h.outside (hu hy) he⟩
    rw [reserve,card_union_of_disjoint hd,card_sdiff_of_subset ht,← he,
      Nat.sub_add_cancel (card_le_card ht),card_sdiff_of_subset h.sub]
  have aux {x y} (e : G.Link (G.reserve s t u) x y) (hx : x ∈ t) : False := by
    have hxu := mem_union.mp e.left |>.resolve_left fun a =>
      (mem_sdiff.mp (mem_sdiff.mp a).1).2 hx
    rcases mem_union.mp e.right with a|a
    · exact (mem_sdiff.mp a).2 (mem_biUnion.mpr ⟨x,hxu,G.mem_nb.mpr ⟨hs e.right,e.edge⟩⟩)
    exact h.clean ⟨hx,hu a,e.edge⟩
  intro x y e
  exact (h.cover (e.mono hs)).elim (aux e) (aux e.symm)

theorem many (U : Finset (Finset V))
    (hu : ∀ u ∈ U, u ⊆ t ∧ (u.biUnion (G.nb s)).card = u.card) :
    U.card ≤ G.freq s (s.card-t.card) 0 := by
  apply card_le_card_of_injOn (G.reserve s t)
  · exact fun u a => h.exchange (hu u a).1 (hu u a).2
  intro u a w b e
  rw [← returns (s:=s) (G:=G) (hu u a).1,e,returns (hu w b).1]

theorem covers : 1 ≤ G.freq s (s.card-t.card) 0 := by
  simpa using h.many {∅} (by simp)

theorem second (hu : u ⊆ t) (hc : u.Nonempty) (he : (u.biUnion (G.nb s)).card = u.card) :
    2 ≤ G.freq s (s.card-t.card) 0 := by
  have ht : ∀ w ∈ ({u,∅} : Finset (Finset V)), w ⊆ t ∧ (w.biUnion (G.nb s)).card = w.card := by
    intro w hw
    rcases mem_insert.mp hw with rfl|a
    · exact ⟨hu,he⟩
    simp [mem_singleton.mp a]
  simpa [hc.ne_empty] using h.many _ ht

theorem switches (hr : G.Rank s t.card) (hu : u ⊆ t)
    (he : ∀ x ∈ u, G.degree s x = 1) :
    2 ^ u.card ≤ G.freq s (s.card-t.card) 0 := by
  rw [← card_powerset]
  refine h.many _ fun w hw => ?_
  have hwu := mem_powerset.mp hw
  have hwt := hwu.trans hu
  refine ⟨hwt,?_⟩
  rw [card_biUnion]
  · calc
      _ = ∑ _ ∈ w, 1 := sum_congr rfl fun x hx => he x (hwu hx)
      _ = _ := by simp
  exact fun x hx y hy hxy => h.only_leaf hr (hwt hx) (he x (hwu hx)) (hwt hy) hxy.symm

end Basis

end Net

end CommonGraphs

end
end CommutingLifts
