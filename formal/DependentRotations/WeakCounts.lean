import DependentRotations.WeakCompare

/-!
# Counting labels by a finite list of commuting increments

Starting at an arbitrary state, process the letters from the right.
Only the final state and counts of state transitions are required.
-/

noncomputable section
namespace DependentRotations.Mixing
open Finset

variable {S I α A : Type*} [Group I] [CommMonoid A]

theorem collect_steps (v : α → I) (r : S → I) (t : S → α → S)
    (f : A →* I) (δ : S × α → A)
    (h : ∀ i a, v a * r i = r (t i a) * f (δ (i,a))) (w : List α) (i : S) :
    ∃ (j : S) (l : List (S × α)), l.length = w.length ∧
      wordValue v w * r i = r j * f (l.map δ).prod := by
  induction w with
  | nil =>
    refine ⟨i, [], rfl, ?_⟩
    simp [wordValue]
  | cons a w ih =>
    obtain ⟨j,l,hl,he⟩ := ih
    refine ⟨t j a, (j,a)::l, by simp only [List.length_cons, hl], ?_⟩
    change v a * wordValue v w * r i = r (t j a) * f (δ (j,a) * (l.map δ).prod)
    rw [mul_assoc, he, ← mul_assoc, h, map_mul, mul_assoc]

theorem record_counts {D : Type*} [Fintype D] {m : ℕ} (δ : D → A)
    (l : List D) (hm : l.length = m) :
    ∃ count : D → Fin (m+1), (l.map δ).prod = ∏ i, δ i ^ (count i).val := by
  classical
  refine ⟨fun i => ⟨l.count i, Nat.lt_succ_of_le (List.count_le_length.trans hm.le)⟩, ?_⟩
  rw [prod_list_map_count]
  refine prod_subset (subset_univ _) ?_
  intro i _ hi
  rw [List.count_eq_zero_of_not_mem (mt List.mem_toFinset.mpr hi), pow_zero]

theorem count_inverse_words [Fintype S] [Fintype α] (v : α → I)
    (r : S → I) (t : S → α → S) (f : A →* I) (δ : S × α → A)
    (h : ∀ i a, v a * r i = r (t i a) * f (δ (i,a))) (i : S) (m : ℕ) :
    ∃ s : Finset I, s.card ≤ Fintype.card S * (m+1) ^ Fintype.card (S × α) ∧
      ∀ w : List α, w.length = m → (wordValue v w)⁻¹ ∈ s := by
  classical
  let decode (u : S × ((S × α) → Fin (m+1))) : I :=
    (r u.1 * f (∏ a, δ a ^ (u.2 a).val) * (r i)⁻¹)⁻¹
  refine ⟨univ.image decode, card_image_le.trans ?_, ?_⟩
  · rw [card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  · intro w hw
    obtain ⟨j,l,hl,he⟩ := collect_steps v r t f δ h w i
    obtain ⟨n,hn⟩ := record_counts δ l (hl.trans hw)
    refine mem_image.mpr ⟨(j,n),mem_univ _,?_⟩
    change (r j * f (∏ a, δ a ^ (n a).val) * (r i)⁻¹)⁻¹ = _
    rw [← hn, ← he, mul_inv_cancel_right]

end DependentRotations.Mixing
