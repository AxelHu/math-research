module

public import FourAnalysis.Popular

@[expose] public section

/-!
# A dense neighbourhood with few bad pairs
-/

namespace FourAnalysis.Inversion

noncomputable section
open Finset
open scoped BigOperators ComplexConjugate

namespace Popular

open scoped Classical Pointwise

variable {Y : Type*} [AddCommGroup Y] [Fintype Y] {ε : ℝ}

lemma many_edges (A : Finset Y) (hA : A.Nonempty) (he : 0 < ε) (he' : ε ≤ 1/2)
    (ha : ε * (A.card : ℝ) ^ 3 ≤ energy A) :
    ε ^ 2 * (A.card : ℝ) ^ 2 ≤
      ∑ y ∈ A, ((nbr A (pop A (ε ^ 2 * A.card)) y).card : ℝ) := by
  have hn : 0 < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
  have h := ha.trans (energy_split A (ε ^ 2 * A.card) (by positivity))
  have he₂ : 2 * ε ^ 2 ≤ ε := by nlinarith
  apply le_of_mul_le_mul_left _ hn
  linarith [mul_le_mul_of_nonneg_right he₂ (by positivity : 0 ≤ (A.card : ℝ) ^ 3)]

lemma select_nbr (A D : Finset Y) (hA : A.Nonempty) (he : 0 < ε) (he' : ε ≤ 1/2)
    (hedge : ε ^ 2 * (A.card : ℝ) ^ 2 ≤ ∑ y ∈ A, ((nbr A D y).card : ℝ)) :
    ∃ S ⊆ A, ε ^ 3 * A.card ≤ (S.card : ℝ) ∧
      holes S (pop D (ε ^ 10 * A.card)) ≤ (S.card : ℝ) ^ 2 / 8 := by
  let n : ℝ := A.card
  let E := pop D (ε ^ 10 * n)
  have hn : 0 < n := Nat.cast_pos.mpr hA.card_pos
  have ht : (∑ y ∈ A, holes (nbr A D y) E) ≤ n ^ 2 * (ε ^ 10 * n) :=
    holes_total _ _ _ (by positivity)
  have hsum : (∑ _ ∈ A, ε ^ 9 * n ^ 2) ≤
      ∑ y ∈ A, (ε ^ 6 * n * (nbr A D y).card - holes (nbr A D y) E) := by
    rw [sum_const, nsmul_eq_mul, sum_sub_distrib, ← mul_sum]
    change n * (ε ^ 9 * n ^ 2) ≤ _
    have hed : ε ^ 8 * n ^ 3 ≤ ε ^ 6 * n * ∑ y ∈ A, ((nbr A D y).card : ℝ) := by
      calc
        _ = ε ^ 6 * n * (ε ^ 2 * n ^ 2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hedge (by positivity)
    have hs : ε + ε ^ 2 ≤ 1 := by nlinarith
    linarith only [ht, hed, mul_le_mul_of_nonneg_right hs
      (by positivity : 0 ≤ ε ^ 8 * n ^ 3)]
  obtain ⟨y, -, hy⟩ := exists_le_of_sum_le hA hsum
  let S := nbr A D y
  have hscore : ε ^ 9 * n ^ 2 ≤ ε ^ 6 * n * S.card - holes S E := hy
  have hsize : ε ^ 3 * n ≤ (S.card : ℝ) := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < ε ^ 6 * n)
    have hz : 0 ≤ holes S E := sum_nonneg (fun _ _ => Nat.cast_nonneg _)
    linarith
  refine ⟨S, filter_subset _ _, hsize, ?_⟩
  have hs : ε ^ 6 * n ≤ (S.card : ℝ) / 8 := by
    have hh : ε ^ 3 ≤ (1:ℝ) / 8 := by
      exact (pow_le_pow_left₀ he.le he' 3).trans (by norm_num)
    have hl := mul_le_mul_of_nonneg hh hsize (by positivity) (Nat.cast_nonneg _)
    linarith
  change holes S E ≤ _
  linarith only [hscore, mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg S.card),
    (show 0 ≤ ε ^ 9 * n ^ 2 by positivity)]

omit [Fintype Y] in
lemma select_vertices (S E : Finset Y) (hs : 0 < (S.card : ℝ))
    (hh : holes S E ≤ (S.card : ℝ) ^ 2 / 8) :
    ∃ B ⊆ S, (S.card : ℝ) / 2 ≤ B.card ∧
      ∀ x ∈ B, ((missing S E x).card : ℝ) ≤ S.card / 4 := by
  let P := fun x => ((missing S E x).card : ℝ) ≤ S.card / 4
  let T := S.filter (fun x => ¬ P x)
  have ht : (T.card : ℝ) * ((S.card : ℝ)/4) ≤ holes S E := by
    rw [← nsmul_eq_mul]
    refine (card_nsmul_le_sum T (fun x => ((missing S E x).card : ℝ)) _
      (fun x hx => (not_le.mp (mem_filter.mp hx).2).le)).trans ?_
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.cast_nonneg _)
  have hsize : (T.card : ℝ) ≤ S.card / 2 := by
    apply le_of_mul_le_mul_right _ hs
    linarith
  refine ⟨S.filter P, filter_subset _ _, ?_, fun x hx => (mem_filter.mp hx).2⟩
  have hs' : ((S.filter P).card : ℝ) + T.card = S.card := by
    rw [← Nat.cast_add, show (S.filter P).card + T.card = S.card from
      card_filter_add_card_filter_not P]
  linarith

omit [Fintype Y] in
lemma common_good (S E : Finset Y) {x z : Y}
    (hx : ((missing S E x).card : ℝ) ≤ S.card / 4)
    (hz : ((missing S E z).card : ℝ) ≤ S.card / 4) :
    (S.card : ℝ)/2 ≤ reps E (x-z) := by
  let T := missing S E x ∪ missing S E z
  have hT : ((S \ T).card : ℝ) ≤ reps E (x-z) := by
    refine Nat.cast_le.mpr ((card_le_card ?_).trans (common_reps S E x z))
    intro y hy
    obtain ⟨hy, hn⟩ := mem_sdiff.mp hy
    simp only [T, mem_union, missing, mem_filter, hy, true_and, not_or, not_not] at hn
    exact mem_filter.mpr ⟨hy, hn⟩
  have h₁ : (T.card : ℝ) ≤ (missing S E x).card + ((missing S E z).card : ℝ) := by
    exact_mod_cast card_union_le (missing S E x) (missing S E z)
  have h₂ : (S.card : ℝ) ≤ (S \ T).card + (T.card : ℝ) := by
    exact_mod_cast card_le_card_sdiff_add_card (s := S) (t := T)
  linarith

end Popular

end
end FourAnalysis.Inversion
