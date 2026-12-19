import EntropyIncidence.Deletion
import EntropyIncidence.Estimate

noncomputable section

namespace EntropyIncidence

open scoped Classical
open Real

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

variable {w : ι → κ → ℝ} {R : ι → Finset κ} {q s x r : ℝ} {b G : ℕ}

omit [Fintype ι] in
/-- Convert a column deletion in the permitted table to the two support
bounds for every admissible law, including laws on a proper subtable. -/
theorem width_after_deletion (hf : Fits R w) (hg : ∀ i, (R i).card ≤ G)
    (hG : (G : ℝ) ≤ exp (s+x)) (hb : ∀ n : ℕ, n < b → (n : ℝ) ≤ exp s)
    {D : Finset κ} (hd : Deletes R b D) (i : ι) :
    (((active (w i)) ∩ D).card : ℝ) ≤ exp (s+x) ∧
      (((active (w i)) ∩ Dᶜ).card : ℝ) ≤ exp s := by
  constructor
  · have hs : active (w i) ∩ D ⊆ R i := Finset.inter_subset_left.trans (hf i)
    exact le_trans (Nat.cast_le.mpr ((Finset.card_le_card hs).trans (hg i))) hG
  have hs : active (w i) ∩ Dᶜ ⊆ R i \ D := by
    intro j hj
    obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hj
    exact Finset.mem_sdiff.mpr ⟨hf i h1, Finset.mem_compl.mp h2⟩
  exact hb _ (lt_of_le_of_lt (Finset.card_le_card hs) (hd i))

omit [Fintype ι] [Fintype κ] in
theorem deletion_nonempty {D : Finset κ} (hd : Deletes R b D)
    (ha : ∃ i, b ≤ (R i).card) : 0 < (D.card : ℝ) := by
  obtain ⟨i, hi⟩ := ha
  obtain ⟨j, hj, hh⟩ := Finset.exists_mem_notMem_of_card_lt_card ((hd i).trans_le hi)
  have ht : j ∈ D := by
    by_contra hn
    exact hh (Finset.mem_sdiff.mpr ⟨hj, hn⟩)
  exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨j, ht⟩)

/-- Choose the same maximum packing and minimum deletion for every input law,
order, threshold and penalty gap. -/
theorem packed_information (R : ι → Finset κ) (hb : 0 < b) (ha : ∃ i, b ≤ (R i).card)
    (hg : ∀ i, (R i).card ≤ G) :
    ∃ I F D, Packs R b I F ∧ (∀ J H, Packs R b J H → J.card ≤ I.card) ∧
      Deletes R b D ∧ (∀ C, Deletes R b C → D.card ≤ C.card) ∧
      I.card ≤ D.card ∧ D.card ≤ G * I.card ∧
      ∀ w, Joint w → Fits R w → ∀ q s x r : ℝ, 0 ≤ q → q ≤ 1 →
        0 ≤ s → 0 ≤ x → 0 ≤ r → (G : ℝ) ≤ exp (s+x) →
        (∀ n : ℕ, n < b → (n : ℝ) ≤ exp s) →
        powerSum q (rows w) * (renyi q (cols w) - renyi q (rows w) - s) +
          penalty q r * lowWeight w s r ≤ 2 * powerSum q (rows w) +
          x * (highWeight w D s * exp ((1-q)*(-log (highWeight w D s) + log D.card))) := by
  obtain ⟨I, F, D, hp, hm, hd, hmin, hlo, hhi⟩ := packing_deletion R hb hg
  refine ⟨I, F, D, hp, hm, hd, hmin, hlo, hhi, ?_⟩
  intro w h hf q s x r hq hq' hs hx hr hG ht
  have hw := width_after_deletion hf hg hG ht hd
  exact h.information_bound hq hq' hs hx hr D (fun i => (hw i).1)
    (fun i => (hw i).2) (deletion_nonempty hd ha) le_rfl

end EntropyIncidence
