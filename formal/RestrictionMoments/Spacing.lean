import RestrictionMoments.Layer

/-!
# Selecting a grid point with prescribed gaps
-/

namespace RestrictionMoments

noncomputable section
open Finset Module
open scoped Classical RealInnerProductSpace

variable {J E : Type*} [Fintype J]

variable {B : Finset ℝ}

theorem difference_count (hB : 0 < B.card) (i j : J) (c : ℝ) :
    ((univ : Finset (J → B)).filter fun u =>
      i ≠ j ∧ (u i).val - (u j).val = c).card * B.card ≤ Fintype.card (J → B) := by
  by_cases h : i = j
  · subst j
    simp
  let v : Space J := EuclideanSpace.single i 1 - EuclideanSpace.single j 1
  have hv : v ≠ 0 := by
    intro h0
    have hi := PiLp.ext_iff.mp h0 i
    simp [v, h] at hi
  refine affine_slice hB hv c _ ?_
  intro u hu
  rw [← (mem_filter.mp hu).2.2]
  unfold v
  have he (k : J) : ⟪EuclideanSpace.single k (1 : ℝ), sample u⟫ = (u k).val := by
    apply (EuclideanSpace.inner_single_left k (1 : ℝ) (sample u)).trans
    simp [sample]
  rw [inner_sub_left, he, he]

def Spaced (G : Finset ℝ) (u : J → B) : Prop :=
  ∀ i j, i ≠ j → (u i).val - (u j).val ∉ G

theorem many_spaced (G : Finset ℝ)
    (h : 2 * (Fintype.card J * (Fintype.card J * G.card)) < B.card) :
    Fintype.card (J → B) <
      2 * ((univ : Finset (J → B)).filter (Spaced G)).card := by
  let F (z : J × J × ↥G) := (univ : Finset (J → B)).filter fun u =>
    z.1 ≠ z.2.1 ∧ (u z.1).val - (u z.2.1).val = z.2.2.val
  let D := univ.biUnion F
  have hB : 0 < B.card := lt_of_le_of_lt (Nat.zero_le _) h
  have hN : 0 < Fintype.card (J → B) := by
    rw [Fintype.card_fun, Fintype.card_coe]
    exact pow_pos hB _
  have hc : 2 * D.card < Fintype.card (J → B) := by
    apply Nat.lt_of_mul_lt_mul_right (a := B.card)
    rw [mul_assoc]
    apply lt_of_le_of_lt (Nat.mul_le_mul_left 2
      (Nat.mul_le_mul_right B.card (card_biUnion_le (s := univ) (t := F))))
    rw [sum_mul]
    refine lt_of_le_of_lt (Nat.mul_le_mul_left 2
      (sum_le_sum (fun z _ => difference_count hB z.1 z.2.1 z.2.2.val))) ?_
    rw [sum_const, card_univ, smul_eq_mul, Fintype.card_prod, Fintype.card_prod,
      Fintype.card_coe, ← mul_assoc, mul_comm _ B.card]
    exact Nat.mul_lt_mul_of_pos_right h hN
  have hs : univ \ D ⊆ univ.filter (Spaced G) := by
    intro u hu
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    intro i j hij he
    exact (mem_sdiff.mp hu).2 (mem_biUnion.mpr ⟨(i, j, ⟨_, he⟩), mem_univ _,
      mem_filter.mpr ⟨mem_univ _, hij, rfl⟩⟩)
  have hn := card_sdiff_add_card_eq_card (subset_univ D)
  rw [card_univ] at hn
  have hm := card_le_card hs
  omega

theorem select_spaced (G : Finset ℝ)
    (h : 2 * (Fintype.card J * (Fintype.card J * G.card)) < B.card)
    (f : (J → B) → ℝ) (hf : ∀ u, 0 ≤ f u)
    {L : ℝ} (hs : ∑ u, f u ≤ (Fintype.card (J → B) : ℝ) * L) :
    ∃ u : J → B, Spaced G u ∧ f u ≤ 2 * L := by
  let s := (univ : Finset (J → B)).filter (Spaced G)
  have hc : Fintype.card (J → B) < 2 * s.card := many_spaced G h
  have hN : 0 < (Fintype.card (J → B) : ℝ) := by
    have hB : 0 < B.card := lt_of_le_of_lt (Nat.zero_le _) h
    have hp : 0 < Fintype.card (J → B) := by
      rw [Fintype.card_fun, Fintype.card_coe]
      exact pow_pos hB _
    exact_mod_cast hp
  have hL : 0 ≤ L := nonneg_of_mul_nonneg_right
    ((sum_nonneg fun i _ => hf i).trans hs) hN
  have he : s.Nonempty := card_pos.mp (by omega)
  by_contra! h'
  have hlt : (∑ _u ∈ s, 2 * L) < ∑ u ∈ s, f u :=
    sum_lt_sum_of_nonempty he fun u hu => h' u (mem_filter.mp hu).2
  rw [sum_const, nsmul_eq_mul, ← mul_assoc, mul_comm _ (2 : ℝ)] at hlt
  have hsum := sum_le_sum_of_subset_of_nonneg (f := f) (subset_univ s)
    (fun u _ _ => hf u)
  exact not_le_of_gt (hlt.trans_le (hsum.trans hs)) (mul_le_mul_of_nonneg_right
    (by exact_mod_cast hc.le) hL)

end
end RestrictionMoments
