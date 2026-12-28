module
public import CommutingLifts.CommonGraphsPentagon

/-!
# Two-centre graphs and the two rigid shapes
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

/-- We keep the locations of both centres, not just the degrees. -/
structure Two (G : Net V) (s : Finset V) (a b : V) : Prop where
  ne : a ≠ b
  basis : G.Basis s {a,b}

def Allowed (X Y : Finset V) : Prop :=
  (Disjoint X Y ∧ (X.card = 1 ∨ Y.card = 1)) ∨
  (2 ≤ X.card ∧ 2 ≤ Y.card ∧ (X ⊆ Y ∨ Y ⊆ X))

omit [LinearOrder V] in
theorem Allowed.symm {X Y : Finset V} (h : Allowed X Y) : Allowed Y X := by
  rcases h with ⟨e,d⟩|⟨p,q,e⟩
  · exact Or.inl ⟨e.symm,d.symm⟩
  exact Or.inr ⟨q,p,e.symm⟩

/-- The pointwise consequence of the two-centre rigidity theorem. -/
structure Rigid (G : Net V) (s : Finset V) : Prop where
  exists_pair : ∃ a b, G.Two s a b
  every : ∀ {a b}, G.Two s a b → Allowed (G.nb s a) (G.nb s b)

theorem Rank.pair_or_five (h : G.Rank s 2) (ht : G.TriangleFree s) :
    (∃ a b, G.Two s a b) ∨ ∃ a b c d e, G.Five s a b c d e := by
  rcases h.cover_or_ring ht with ⟨t,hc,hb⟩|⟨n,f,p,hn,hk⟩
  · obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp hc
    exact Or.inl ⟨a,b,hab,hb⟩
  obtain rfl : n=5 := by omega
  exact Or.inr ⟨_,_,_,_,_,p.five⟩

omit [LinearOrder V] in
theorem Basis.degree_bound (h : G.Basis s t) (hu : u ∈ s) (ha : u ∉ t) :
    G.degree s u ≤ t.card := by
  apply card_le_card
  intro v hv
  exact (h.cover (show G.Link s u v from
    ⟨hu,(G.mem_nb.mp hv).1,(G.mem_nb.mp hv).2⟩)).resolve_left ha

variable {a b : V}

namespace Two

theorem symm (p : G.Two s a b) : G.Two s b a :=
  ⟨p.ne.symm,by rw [show ({b,a} : Finset V) = {a,b} from insert_comm b a ∅]; exact p.basis⟩

theorem left (p : G.Two s a b) : a ∈ s := p.basis.sub (by simp)
theorem right (p : G.Two s a b) : b ∈ s := p.symm.left

theorem centres (p : G.Two s a b) : ¬G.Adj a b :=
  fun e => p.basis.clean (u:=a) (v:=b) ⟨by simp,by simp,e⟩

theorem away (p : G.Two s a b) : b ∉ G.nb s a := fun e => p.centres (G.mem_nb.mp e).2

theorem count (p : G.Two s a b) : G.size s = G.degree s a + G.degree s b := by
  rw [p.basis.count,sum_pair p.ne]

theorem low (p : G.Two s a b) (hu : u ∈ s) (ha : u ≠ a) (hb : u ≠ b) :
    G.degree s u ≤ 2 := by
  have := p.basis.degree_bound hu (by simp [ha,hb])
  rwa [card_pair p.ne] at this

theorem both (p : G.Two s a b) (hr : G.Rank s 2) :
    0 < G.degree s a ∧ 0 < G.degree s b := by
  have h : G.Rank s ({a,b} : Finset V).card := by rw [card_pair p.ne]; exact hr
  exact ⟨p.basis.active h (by simp),p.basis.active h (by simp)⟩

theorem light (p : G.Two s a b) (hr : G.Rank s 2) (hd : G.degree s a = 1) :
    Disjoint (G.nb s a) (G.nb s b) := by
  have h : G.Rank s ({a,b} : Finset V).card := by rw [card_pair p.ne]; exact hr
  exact p.basis.only_leaf h (by simp) hd (by simp) p.ne.symm

theorem on_part (p : G.Two s a b) {U : Finset V} (h : U ⊆ s) :
    G.size U = (if a ∈ U then (G.nb s a ∩ U).card else 0) +
      (if b ∈ U then (G.nb s b ∩ U).card else 0) := by
  rw [p.basis.slice h,sum_pair p.ne]

theorem hits (p : G.Two s a b) (e : G.Link s u v) :
    u = a ∨ u = b ∨ v = a ∨ v = b := by
  simpa [or_assoc] using p.basis.cover e

end Two

end Net

end CommonGraphs

end
end CommutingLifts
