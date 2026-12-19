import EntropyIncidence.Packing

noncomputable section

namespace EntropyIncidence

open scoped Classical
open Real

variable {ι κ : Type*}

variable {R : ι → Finset κ} {b G : ℕ} {I : Finset ι} {F : ι → Finset κ}

theorem Packs.extend (h : Packs R b I F) {a : ι} (ha : a ∉ I)
    (he : b ≤ (R a \ I.biUnion R).card) :
    ∃ H, Packs R b (insert a I) H := by
  let T := R a \ I.biUnion R
  let H (i : ι) := if i = a then T else F i
  have hold (i : ι) (hi : i ∈ I) : H i = F i :=
    if_neg (show i ≠ a from fun heq => ha (heq ▸ hi))
  have hnew : H a = T := if_pos rfl
  have hd (i : ι) (hi : i ∈ I) : Disjoint (H a) (H i) := by
    rw [hnew, hold i hi, Finset.disjoint_left]
    intro j hj hji
    exact (Finset.mem_sdiff.mp hj).2 (Finset.mem_biUnion.mpr ⟨i, hi, h.subset i hi hji⟩)
  refine ⟨H, ?_, ?_, ?_⟩
  · intro i hi
    rcases Finset.mem_insert.mp hi with rfl|hi
    · rw [hnew]
      exact Finset.sdiff_subset
    rw [hold i hi]
    exact h.subset i hi
  · intro i hi
    rcases Finset.mem_insert.mp hi with rfl|hi
    · rw [hnew]; exact he
    rw [hold i hi]
    exact h.size i hi
  intro i hin j hjn hij
  rcases Finset.mem_insert.mp hin with hei|hi
  · subst i
    rcases Finset.mem_insert.mp hjn with hej|hj
    · exact False.elim (hij hej.symm)
    exact hd j hj
  rcases Finset.mem_insert.mp hjn with hej|hj
  · subst j
    exact (hd i hi).symm
  rw [hold i hi, hold j hj]
  exact h.disjoint i hi j hj hij

theorem Packs.remove (h : Packs R b I F) (hb : 0 < b)
    (hm : ∀ J H, Packs R b J H → J.card ≤ I.card) : Deletes R b (I.biUnion R) := by
  intro i
  by_cases hi : i ∈ I
  · have hs := Finset.subset_biUnion_of_mem R hi
    rwa [Finset.sdiff_eq_empty_iff_subset.mpr hs, Finset.card_empty]
  by_contra! he
  obtain ⟨H, ht⟩ := h.extend hi he
  have hs := hm _ H ht
  rw [Finset.card_insert_of_notMem hi] at hs
  exact (Nat.not_succ_le_self _) hs

theorem removal_size (I : Finset ι) (hg : ∀ i, (R i).card ≤ G) :
    (I.biUnion R).card ≤ G * I.card := by
  apply le_trans Finset.card_biUnion_le
  have he := Finset.sum_le_card_nsmul I (fun i => (R i).card) G (fun i _ => hg i)
  rwa [smul_eq_mul, Nat.mul_comm] at he

/-- The maximum packing and the minimum deletion certificate, including the case b > G. -/
theorem packing_deletion [Fintype ι] [Fintype κ] (R : ι → Finset κ)
    (hb : 0 < b) (hg : ∀ i, (R i).card ≤ G) :
    ∃ I F D, Packs R b I F ∧ (∀ J H, Packs R b J H → J.card ≤ I.card) ∧
      Deletes R b D ∧ (∀ C, Deletes R b C → D.card ≤ C.card) ∧
      I.card ≤ D.card ∧ D.card ≤ G * I.card := by
  obtain ⟨I, F, h, hm⟩ := maximal_packing R b
  have hu := h.remove hb hm
  let S := Finset.univ.filter (Deletes R b)
  have hn : S.Nonempty := ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩⟩
  obtain ⟨D, hd, hdmin⟩ := Finset.exists_min_image S Finset.card hn
  have hv := (Finset.mem_filter.mp hd).2
  have ht (C : Finset κ) (hc : Deletes R b C) : D.card ≤ C.card :=
    hdmin C (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)
  exact ⟨I, F, D, h, hm, hv, ht, h.lower hv, (ht _ hu).trans (removal_size I hg)⟩

end EntropyIncidence
