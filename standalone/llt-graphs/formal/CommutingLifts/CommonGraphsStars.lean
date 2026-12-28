module
public import CommutingLifts.CommonGraphsLeaves

/-!
# Degree and deletion counts for disjoint stars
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
/-- Contribution to a vertex-deletion count of the three centres. -/
def fromRoots (G : Net V) (s : Finset V) (a b c : V) (j : ℕ) :=
  hit ((G.nb s b).card + (G.nb s c).card) j +
    (hit ((G.nb s a).card + (G.nb s c).card) j +
     hit ((G.nb s a).card + (G.nb s b).card) j)

theorem Three.split (p : G.Three s a b c) (j : ℕ) :
    G.removed s j = G.fromRoots s a b c j +
      ∑ x ∈ s \ {a,b,c}, hit (G.size (s.erase x)) j := by
  rw [sum_removed,← sum_sdiff p.basis.sub,add_comm,
    sum_insert (by simp [p.ab,p.ac]),sum_insert (by simp [p.bc]),sum_singleton]
  congr 1
  have he {x : V} (hx : x ∈ s) : G.size (s.erase x)=j ↔ j + G.degree s x =
      G.degree s a + (G.degree s b + G.degree s c) := by rw [degree_test hx,p.count]
  simp only [he p.left,he p.rotate.left,he p.rotate.rotate.left,fromRoots,hit,degree]
  congr 1
  · exact if_congr (by omega) rfl rfl
  congr 1 <;> exact if_congr (by omega) rfl rfl

theorem Three.lower (p : G.Three s a b c) (j : ℕ) :
    G.fromRoots s a b c j ≤ G.removed s j := by
  rw [p.split j]
  exact Nat.le_add_right _ _

structure Stars (G : Net V) (s : Finset V) (a b c : V)  : Prop extends G.Three s a b c where
  ha : (G.nb s a).card = 1
  hb : (G.nb s b).card = 1
  hc : 1 ≤ (G.nb s c).card
  dab : Disjoint (G.nb s a) (G.nb s b)
  dac : Disjoint (G.nb s a) (G.nb s c)
  dbc : Disjoint (G.nb s b) (G.nb s c)

namespace Stars
variable (p : G.Stars s a b c)
include p

theorem leaves :
    G.nb s a ∪ (G.nb s b ∪ G.nb s c) ⊆ s \ {a,b,c} := by
  intro x hx
  rw [mem_sdiff]
  rcases mem_union.mp hx with hx|hx
  · exact ⟨G.nb_sub hx,p.toThree.outside hx⟩
  rcases mem_union.mp hx with hx|hx
  · refine ⟨G.nb_sub hx,?_⟩
    simpa only [insert_comm a b] using p.toThree.flip.outside hx
  refine ⟨G.nb_sub hx,?_⟩
  rw [show ({a,b,c} : Finset V) = {c,a,b} by ext; simp; tauto]
  exact p.toThree.rotate.rotate.outside hx

theorem n_leaves : (G.nb s a ∪ (G.nb s b ∪ G.nb s c)).card = G.size s := by
  rw [card_union_of_disjoint (disjoint_union_right.mpr ⟨p.dab,p.dac⟩),
    card_union_of_disjoint p.dbc,p.toThree.count']

theorem span : G.size s ≤ s.card - 3 := by
  have h := card_le_card p.leaves
  rwa [p.n_leaves,card_sdiff_of_subset p.basis.sub,
    show ({a,b,c} : Finset V).card = 3 by simp [p.ab,p.ac,p.bc]] at h

theorem outside_degree {x : V} (h : x ∈ s \ {a,b,c}) :
    G.degree s x =
      if x ∈ G.nb s a ∪ (G.nb s b ∪ G.nb s c) then 1 else 0 := by
  rw [p.toThree.side (mem_sdiff.mp h).1 (mem_sdiff.mp h).2]
  by_cases ha : x ∈ G.nb s a
  · simp only [mem_union,ha,Finset.disjoint_left.mp p.dab ha,
      Finset.disjoint_left.mp p.dac ha]
    simp
  by_cases hb : x ∈ G.nb s b
  · simp only [mem_union,ha,hb,Finset.disjoint_left.mp p.dbc hb]
    simp
  simp [ha,hb]

theorem vertices (j : ℕ) :
    G.removed s j = G.fromRoots s a b c j +
      ((s.card - 3 - G.size s) * hit (G.size s) j +
        G.size s * hit (G.size s - 1) j) := by
  rw [p.toThree.split,← sum_sdiff p.leaves]
  let L := G.nb s a ∪ (G.nb s b ∪ G.nb s c)
  let W := s \ {a,b,c}
  have h (x : V) (hx : x ∈ W) :
      G.size (s.erase x) = G.size s - if x ∈ L then 1 else 0 := by
    have hD := G.size_delete (mem_sdiff.mp hx).1
    rw [p.outside_degree hx] at hD
    exact Nat.eq_sub_of_add_eq hD
  congr 1
  · congr 1
    · have hc : (W \ L).card = s.card - 3 - G.size s := by
        rw [card_sdiff_of_subset p.leaves,p.n_leaves,card_sdiff_of_subset p.basis.sub,
          show ({a,b,c} : Finset V).card = 3 by simp [p.ab,p.ac,p.bc]]
      rw [← hc,← smul_eq_mul,← sum_const]
      exact sum_congr rfl fun x hx => by
        rw [h x (mem_sdiff.mp hx).1,ite_eq_right (mem_sdiff.mp hx).2,Nat.sub_zero]
    conv_rhs => lhs; rw [← p.n_leaves]
    rw [← smul_eq_mul,← sum_const]
    exact sum_congr rfl fun x hx => by rw [h x (p.leaves hx),ite_eq_left hx]

theorem edges :
    G.marked s 2 = (if (G.nb s c).card = 1 then 2 else 0) + (G.nb s c).card := by
  rw [p.toThree.marked_eq,p.toThree.lone p.dab p.dac,
    p.toThree.rotate.lone p.dbc p.dab.symm,
    p.toThree.rotate.rotate.lone p.dac.symm p.dbc.symm,p.ha,p.hb]
  split_ifs <;> omega

end Stars

end Net

end CommonGraphs

end
end CommutingLifts
