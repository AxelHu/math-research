import EntropyIncidence.Optimum

noncomputable section

namespace EntropyIncidence

open scoped Classical
open Real

variable {ι κ : Type*}

/-- Each selected row reserves at least b distinct columns. -/
structure Packs (R : ι → Finset κ) (b : ℕ) (I : Finset ι) (F : ι → Finset κ) : Prop where
  subset : ∀ i ∈ I, F i ⊆ R i
  size : ∀ i ∈ I, b ≤ (F i).card
  disjoint : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (F i) (F j)

def Deletes (R : ι → Finset κ) (b : ℕ) (D : Finset κ) :=
  ∀ i, (R i \ D).card < b

variable {R : ι → Finset κ} {b G : ℕ} {I : Finset ι} {F : ι → Finset κ}

theorem maximal_packing [Fintype ι] (R : ι → Finset κ) (b : ℕ) :
    ∃ I F, Packs R b I F ∧ ∀ J H, Packs R b J H → J.card ≤ I.card := by
  let S := Finset.univ.filter (fun J => ∃ H, Packs R b J H)
  have he : Packs R b ∅ (fun _ => ∅) := by
    constructor <;> simp
  have hn : S.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, he⟩⟩
  obtain ⟨I, hi, hm⟩ := Finset.exists_max_image S Finset.card hn
  obtain ⟨F, hf⟩ := (Finset.mem_filter.mp hi).2
  exact ⟨I, F, hf, fun J H hj => hm J (Finset.mem_filter.mpr ⟨Finset.mem_univ _, H, hj⟩)⟩

theorem Packs.lower (h : Packs R b I F) {D : Finset κ} (hd : Deletes R b D) : I.card ≤ D.card := by
  let f (i : ι) := F i ∩ D
  have hn (i : ι) (hi : i ∈ I) : 1 ≤ (f i).card := by
    obtain ⟨j, hj, hnot⟩ := Finset.exists_mem_notMem_of_card_lt_card
      ((hd i).trans_le (h.size i hi))
    have he : j ∈ D := by
      by_contra ht
      exact hnot (Finset.mem_sdiff.mpr ⟨h.subset i hi hj, ht⟩)
    exact Finset.card_pos.mpr ⟨j, Finset.mem_inter.mpr ⟨hj, he⟩⟩
  have hp : (I : Set ι).PairwiseDisjoint f := by
    intro i hi j hj hne
    exact (h.disjoint i hi j hj hne).mono Finset.inter_subset_left Finset.inter_subset_left
  have hs : I.biUnion f ⊆ D := by
    intro j hj
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hj
    exact (Finset.mem_inter.mp hi).2
  have hl := Finset.card_le_card hs
  rw [Finset.card_biUnion hp] at hl
  apply le_trans _ hl
  simpa using Finset.sum_le_sum (s := I) hn

end EntropyIncidence
