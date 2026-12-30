module
public import PriceFrame.Charge

@[expose] public section

/-!
# Prefix ranks of the errors

We estimate the weighted prefix-rank cost in terms of row ranks on
individual bands. No disjointness hypothesis is needed for the rank
estimate on a union of row sets.
-/

namespace PhasePrices.Frame

noncomputable section
open Finset Module Submodule

variable {I F J : Type*} [Fintype I] [Field F] [LinearOrder J] (A : Matrix I I F)

lemma row_union (S T : Finset I) [DecidableEq I] :
    (rows A (S ∪ T)).rank ≤ (rows A S).rank + (rows A T).rank := by
  have h : rowSpace A (S ∪ T) ≤ rowSpace A S ⊔ rowSpace A T := by
    apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    rcases mem_union.mp i.property with hi | hi
    · exact mem_sup_left (subset_span ⟨⟨i.val,hi⟩,rfl⟩)
    exact mem_sup_right (subset_span ⟨⟨i.val,hi⟩,rfl⟩)
  rw [← rowSpace_dim, ← rowSpace_dim, ← rowSpace_dim]
  exact (finrank_mono h).trans (by
    have hh := finrank_sup_add_finrank_inf_eq (rowSpace A S) (rowSpace A T)
    omega)

lemma row_biUnion [DecidableEq I] (B : J → Finset I) (S : Finset J) :
    (rows A (S.biUnion B)).rank ≤ ∑ j ∈ S, (rows A (B j)).rank := by
  induction S using Finset.induction_on with
  | empty =>
    have hh : (rows A ∅).rank ≤ 0 := by simpa using (rows A ∅).rank_le_card_height
    simpa using hh
  | @insert j S hj ih =>
    rw [biUnion_insert, sum_insert hj]
    exact (row_union A _ _).trans (Nat.add_le_add le_rfl ih)

variable (t : I → J) (S : Finset J)
    (hd : ∀ j ∈ S, ∀ i, i ≤ j → i ∈ S)

include hd in
theorem prefix_rank {j : J} (hj : j ∈ S) :
    (rows A (through t j)).rank ≤ ∑ i ∈ S with i ≤ j, (rows A (band t i)).rank := by
  classical
  have he : through t j = (S.filter (· ≤ j)).biUnion (band t) := by
    ext u
    simp only [through, band, mem_filter, mem_univ, true_and, mem_biUnion]
    exact ⟨fun hu => ⟨t u,⟨hd j hj _ hu,hu⟩,rfl⟩,by rintro ⟨_,⟨_,h⟩,rfl⟩; exact h⟩
  rw [he]
  exact row_biUnion A _ _

include hd in
theorem weighted_prefix (w : J → ℝ) (hw : ∀ j ∈ S, 0 ≤ w j) :
    ∑ j ∈ S, (rows A (through t j)).rank * w j ≤
      ∑ i ∈ S, (rows A (band t i)).rank * ∑ j ∈ S with i ≤ j, w j := by
  calc
    _ ≤ ∑ j ∈ S, (∑ i ∈ S with i ≤ j, ((rows A (band t i)).rank : ℝ)) * w j := by
      apply sum_le_sum
      intro j hj
      apply mul_le_mul_of_nonneg_right _ (hw j hj)
      exact_mod_cast prefix_rank A t S hd hj
    _ = _ := by
      simp only [sum_mul, mul_sum, sum_filter, ite_mul, zero_mul, mul_ite, mul_zero]
      rw [sum_comm]

section Scale

variable {τ : J → ℝ} {q : ℝ} (hq0 : 0 ≤ q) (hq : q < 1)
    (ht : ∀ i ∈ S, 0 ≤ τ i)
    (hg : ∀ i ∈ S, ∀ j ∈ S, i < j → τ j ≤ q * τ i)

include ht hg hq0 in
lemma geometric_on {T : Finset J} (hT : T ⊆ S) (i : J) (hi : i ∈ T)
    (hl : ∀ j ∈ T, i ≤ j) : (∑ j ∈ T, τ j) * (1 - q) ≤ τ i := by
  induction T using Finset.strongInductionOn generalizing i with
  | _ T ih =>
    rw [← add_sum_erase T _ hi, add_mul]
    by_cases hn : (T.erase i).Nonempty
    · let b := (T.erase i).min' hn
      have hb : b ∈ T.erase i := min'_mem _ _
      have hb' := mem_erase.mp hb
      have hh := ih (T.erase i) (erase_ssubset hi) ((erase_subset i T).trans hT)
        b hb (fun j hj => min'_le _ j hj)
      have hstep := hg i (hT hi) b (hT hb'.2) (lt_of_le_of_ne (hl b hb'.2) hb'.1.symm)
      linarith only [hh,hstep]
    rw [not_nonempty_iff_eq_empty.mp hn, sum_empty, zero_mul, add_zero]
    have hq' := mul_nonneg hq0 (ht i (hT hi))
    linarith only [hq']

include ht hg hq0 hq in
lemma geometric_tail {i : J} (hi : i ∈ S) :
    ∑ j ∈ S with i ≤ j, τ j ≤ τ i / (1 - q) :=
  (le_div_iff₀ (sub_pos.mpr hq)).mpr
    (geometric_on S hq0 ht hg (filter_subset _ _) i (mem_filter.mpr ⟨hi,le_rfl⟩)
      (fun _ hj => (mem_filter.mp hj).2))

include hd ht hg hq0 hq in
theorem rank_cost (ε : J → ℝ) {C : ℝ} (hC : 0 ≤ C) (he : ∀ j ∈ S, ε j ^ 2 ≤ C * τ j) :
    ∑ j ∈ S, (rows A (through t j)).rank * ε j ^ 2 ≤
      (C / (1 - q)) * ∑ i ∈ S, (rows A (band t i)).rank * τ i := by
  refine (weighted_prefix A t S hd (fun j => ε j ^ 2) (fun _ _ => sq_nonneg _)).trans ?_
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  have hh : ∑ j ∈ S with i ≤ j, ε j ^ 2 ≤ C * (τ i / (1 - q)) := by
    refine le_trans ?_
      (mul_le_mul_of_nonneg_left (geometric_tail S hq0 hq ht hg hi) hC)
    rw [mul_sum]
    exact sum_le_sum fun j hj => he j (mem_filter.mp hj).1
  refine (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _)).trans_eq ?_
  ring

end Scale

end
end PhasePrices.Frame
