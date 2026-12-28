module
public import CommutingLifts.CommonGraphsTwo
public import CommutingLifts.CommonGraphsMotif

/-!
# Detecting one missing edge in a complete bipartite restriction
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

def privateLeaves (A B : Finset V) := (A ∪ B) \ (A ∩ B)

@[simp] theorem private_iff {A B : Finset V} :
    v ∈ privateLeaves A B ↔ (v ∈ A ∨ v ∈ B) ∧ v ∉ A ∩ B := by
  simp only [privateLeaves,mem_sdiff,mem_union]

theorem priv_count (A B : Finset V) :
    (privateLeaves A B).card + 2*(A ∩ B).card = A.card + B.card := by
  have sub : A ∩ B ⊆ A ∪ B := inter_subset_left.trans subset_union_left
  have he := card_union_add_card_inter A B
  rw [privateLeaves,card_sdiff_of_subset sub]
  have := card_le_card sub
  omega

theorem one_short (A B U : Finset V) :
    (A ∩ U).card + (B ∩ U).card + 1 = 2 * U.card ↔
      ∃ x ∈ U, x ∈ privateLeaves A B ∧ U.erase x ⊆ A ∩ B := by
  have hd := card_union_add_card_inter (A ∩ U) (B ∩ U)
  rw [show (A ∩ U) ∪ (B ∩ U) = (A ∪ B) ∩ U by ext;simp;tauto,
      show (A ∩ U) ∩ (B ∩ U) = (A ∩ B) ∩ U by ext;simp] at hd
  have h₁ := card_le_card (show (A ∩ B) ∩ U ⊆ (A ∪ B) ∩ U from
    inter_subset_inter (inter_subset_left.trans subset_union_left) (Subset.refl _))
  have h₂ := card_le_card (show (A ∪ B) ∩ U ⊆ U from inter_subset_right)
  constructor
  · intro h
    have hall : (A ∪ B) ∩ U = U := eq_of_subset_of_card_le inter_subset_right (by omega)
    have hc : (U \ (A ∩ B)).card = 1 := by
      have he := card_sdiff_add_card_inter U (A ∩ B)
      rw [inter_comm U] at he
      omega
    obtain ⟨x,hx⟩ := card_eq_one.mp hc
    have hx' : x ∈ U \ (A ∩ B) := by rw [hx];simp
    obtain ⟨hu,hn⟩ := mem_sdiff.mp hx'
    have hmu : x ∈ (A ∪ B) ∩ U := hall.symm ▸ hu
    refine ⟨x,hu,mem_sdiff.mpr ⟨(mem_inter.mp hmu).1,hn⟩,?_⟩
    intro y hy
    by_contra he
    have hz := mem_sdiff.mpr ⟨(mem_erase.mp hy).2,he⟩
    rw [hx,mem_singleton] at hz
    exact (mem_erase.mp hy).1 hz
  rintro ⟨x,hx,hm,hs⟩
  obtain ⟨hmu,hmi⟩ := mem_sdiff.mp hm
  have he : (A ∩ B) ∩ U = U.erase x := by
    ext v
    simp only [mem_inter,mem_erase]
    constructor
    · exact fun h => ⟨fun e => hmi (e ▸ mem_inter.mpr h.1),h.2⟩
    exact fun h => ⟨mem_inter.mp (hs (mem_erase.mpr h)),h.2⟩
  have hsub : U ⊆ A ∪ B := by
    intro v hv
    by_cases e : v=x
    · exact e.symm ▸ hmu
    exact mem_union_left _ (mem_inter.mp (hs (mem_erase.mpr ⟨e,hv⟩))).1
  rw [he,inter_eq_right.mpr hsub] at hd
  have := card_erase_add_one hx
  omega

namespace Two
variable {a b : V}

theorem common_eq (G : Net V) (s : Finset V) (a b : V) :
    G.common s {a,b} = G.nb s a ∩ G.nb s b := by
  ext i; simp;tauto

theorem private_out (p : G.Two s a b)
    (hv : v ∈ privateLeaves (G.nb s a) (G.nb s b)) :
    v ∈ s ∧ v ∉ ({a,b} : Finset V) := by
  rcases (private_iff.mp hv).1 with hx|hx
  · exact ⟨(G.mem_nb.mp hx).1,p.basis.outside (by simp : a ∈ ({a,b} : Finset V)) hx⟩
  exact ⟨(G.mem_nb.mp hx).1,p.basis.outside (by simp : b ∈ ({a,b} : Finset V)) hx⟩

theorem on_both (p : G.Two s a b) {U : Finset V} (hs : U ⊆ s)
    (ht : ({a,b} : Finset V) ⊆ U) :
    G.size U = (G.nb s a ∩ (U \ {a,b})).card + (G.nb s b ∩ (U \ {a,b})).card := by
  rw [p.basis.slice' hs,inter_eq_left.mpr ht,sum_pair p.ne]

theorem high (p : G.Two s a b) {U : Finset V} {j : ℕ} (hj : 2 ≤ j)
    (hs : U ⊆ s) (hc : U.card=j+3) (he : G.size U=2*j+1) :
    ({a,b} : Finset V) ⊆ U := by
  by_contra hn
  have ht := card_lt_card (show ({a,b} : Finset V) ∩ U ⊂ {a,b} from
    ⟨inter_subset_left,fun h => hn (h.trans inter_subset_right)⟩)
  rw [card_pair p.ne] at ht
  have hl := p.basis.few hs
  have hd := card_sdiff_add_card_inter U ({a,b} : Finset V)
  rw [inter_comm U] at hd
  have ha : (({a,b} : Finset V) ∩ U).card = 0 ∨ (({a,b} : Finset V) ∩ U).card = 1 :=
    by omega
  rcases ha with ha|ha <;> rw [ha] at hl hd <;> simp at hl <;> omega

end Two

end Net

end CommonGraphs

end
end CommutingLifts
