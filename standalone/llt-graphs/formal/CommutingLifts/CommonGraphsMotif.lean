module
public import CommutingLifts.CommonGraphsDelete
public import Mathlib.Data.Nat.Choose.Basic

/-!
# Reading complete bipartite subgraphs from one-block observations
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

def blocks (G : Net V) (s : Finset V) (n m : ℕ) :=
  (s.powersetCard n).filter fun U => G.size U = m

def freq (G : Net V) (s : Finset V) (n m : ℕ) := (G.blocks s n m).card

@[simp] theorem in_blocks {n m : ℕ} {U : Finset V} :
    U ∈ G.blocks s n m ↔ U ⊆ s ∧ U.card = n ∧ G.size U = m := by
  simp [blocks,and_assoc]

def common (G : Net V) (s t : Finset V) :=
  s.filter fun v => ∀ x ∈ t, G.Adj x v

omit [LinearOrder V] in
@[simp] theorem in_common : v ∈ G.common s t ↔ v ∈ s ∧ ∀ x ∈ t, G.Adj x v :=
  mem_filter

omit [LinearOrder V] in
theorem common_sub (G : Net V) (s t : Finset V) : G.common s t ⊆ s := filter_subset _ _

omit [LinearOrder V] in
theorem common_apart (G : Net V) (s t : Finset V) : Disjoint (G.common s t) t :=
  Finset.disjoint_left.mpr fun i hi ht => G.irrefl _ ((in_common.mp hi).2 i ht)

namespace Basis

variable {U : Finset V}

theorem slice' (h : G.Basis s t) (hs : U ⊆ s) :
    G.size U = ∑ x ∈ t ∩ U, ((G.nb s x) ∩ (U \ t)).card := by
  rw [h.slice hs,← sum_filter,filter_mem_eq_inter]
  refine sum_congr rfl fun x hx => ?_
  congr 1
  ext v
  simp only [mem_inter,mem_sdiff]
  exact ⟨fun p => ⟨p.1,p.2,h.outside (mem_inter.mp hx).1 p.1⟩,fun p => ⟨p.1,p.2.1⟩⟩

theorem few (h : G.Basis s t) (hs : U ⊆ s) :
    G.size U ≤ (t ∩ U).card * (U \ t).card := by
  rw [h.slice' hs]
  calc
    _ ≤ ∑ _x ∈ t ∩ U, (U \ t).card := sum_le_sum fun _ _ => card_le_card inter_subset_right
    _ = _ := by simp

theorem full_iff (h : G.Basis s t) (hs : U ⊆ s) (hs' : t ⊆ U) :
    G.size U = t.card * (U \ t).card ↔ U \ t ⊆ G.common s t := by
  rw [h.slice' hs,inter_eq_left.mpr hs',
    show t.card * (U \ t).card = ∑ _x ∈ t, (U \ t).card by simp]
  constructor
  · intro he
    have eq : ∀ x ∈ t, (G.nb s x ∩ (U \ t)).card = (U \ t).card :=
      (Finset.sum_eq_sum_iff_of_le (fun x _ => card_le_card inter_subset_right)).mp he
    intro v hv
    refine in_common.mpr ⟨hs (mem_sdiff.mp hv).1,fun x hx => ?_⟩
    have hh := Finset.eq_of_subset_of_card_le inter_subset_right (eq x hx).ge
    exact (G.mem_nb.mp (mem_inter.mp (hh.symm ▸ hv :
      v ∈ G.nb s x ∩ (U \ t))).1).2
  intro he
  refine sum_congr rfl fun x hx => ?_
  rw [inter_eq_right.mpr (show U \ t ⊆ G.nb s x from fun v hv =>
    G.mem_nb.mpr ⟨(in_common.mp (he hv)).1,(in_common.mp (he hv)).2 x hx⟩)]

theorem missing (h : G.Basis s t) (hs : U ⊆ s) {j : ℕ}
    (hj : t.card ≤ j) (hn : U.card=t.card+j) (ht : ¬t ⊆ U) :
    G.size U < t.card * j := by
  have hd : (t ∩ U).card < t.card := by
    apply card_lt_card
    exact ⟨inter_subset_left,fun h => ht (Subset.trans h inter_subset_right)⟩
  have hc := card_sdiff_add_card_inter U t
  rw [inter_comm U t] at hc
  have hg : 0 < (t.card - (t ∩ U).card) * (j - (t ∩ U).card) :=
    Nat.mul_pos (by omega) (by omega)
  have hl := h.few hs
  have h1 := Nat.sub_add_cancel hd.le
  have h2 := Nat.sub_add_cancel (hd.le.trans hj)
  nlinarith [congrArg (fun z : ℕ => (t ∩ U).card*z) hc,
    congrArg (fun z : ℕ => z*(j - (t ∩ U).card)) h1,
    congrArg (fun z : ℕ => t.card*z) h2,
    congrArg (fun z : ℕ => (t ∩ U).card*z) h2]

theorem complete (h : G.Basis s t) {j : ℕ} (hj : t.card ≤ j) :
    G.freq s (t.card+j) (t.card*j) = (G.common s t).card.choose j := by
  rw [freq,← card_powersetCard]
  refine card_bij (fun U _ => U \ t) ?_ ?_ ?_
  · intro U hu
    obtain ⟨hs,hn,he⟩ := in_blocks.mp hu
    have ht : t ⊆ U := by
      by_contra hn'
      exact (h.missing hs hj hn hn').ne he
    have hc : (U \ t).card = j := by
      rw [card_sdiff_of_subset ht]
      omega
    exact mem_powersetCard.mpr ⟨(h.full_iff hs ht).mp (by rw [hc];exact he),hc⟩
  · intro U hu W hw e
    obtain ⟨hs,hn,he⟩ := in_blocks.mp hu
    obtain ⟨hs',hn',he'⟩ := in_blocks.mp hw
    have hl : t ⊆ U := by
      by_contra hc;exact (h.missing hs hj hn hc).ne he
    have hr : t ⊆ W := by
      by_contra hc;exact (h.missing hs' hj hn' hc).ne he'
    rw [← sdiff_union_of_subset hl,e,sdiff_union_of_subset hr]
  intro W hw
  obtain ⟨hs,hn⟩ := mem_powersetCard.mp hw
  have hd := (G.common_apart s t).mono_left hs
  have hu : W ∪ t ⊆ s := union_subset (hs.trans (G.common_sub s t)) h.sub
  have hc : (W ∪ t) \ t = W := by
    ext v
    simp only [mem_sdiff,mem_union]
    exact ⟨fun p => p.1.resolve_right p.2,fun p => ⟨Or.inl p,Finset.disjoint_left.mp hd p⟩⟩
  refine ⟨W ∪ t,in_blocks.mpr ⟨hu,?_,?_⟩,hc⟩
  · rw [card_union_of_disjoint hd,hn,add_comm]
  rw [← show ((W ∪ t) \ t).card = j by rw [hc,hn]]
  exact (h.full_iff hu subset_union_right).mpr (by rw [hc];exact hs)

end Basis

end Net

end CommonGraphs

end
end CommutingLifts
