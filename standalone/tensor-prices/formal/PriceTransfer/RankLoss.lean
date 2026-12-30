module
public import PriceTransfer.Relation
public import PriceTransfer.Pivot

@[expose] public section

/-!
# Rank loss on arbitrary finite abelian slices

A slice with at most 2^k relations loses at most 2k deficits.
The proof projects the relation code twice. It does not need a
splitting of the subgroup that parametrizes the slice.
-/

namespace PhasePrices.Transfer

noncomputable section
open Finset

open scoped BigOperators

variable {I W Y : Type*} [LinearOrder I] [Fintype I]
    [AddCommGroup W] [Fintype W] [AddCommGroup Y] [Fintype Y]

private lemma partial_parseval {A : Type*} (S : Finset A) (g : Y → ℂ) (hg : ∀ y, ‖g y‖ ≤ 1)
    (r : A → Dual Y) (hr : Function.Injective r) :
    ∑ x ∈ S, ‖fourier g (r x)‖ ^ 2 ≤ 1 := by
  classical
  rw [← sum_image (f := fun t => ‖fourier g t‖ ^ 2) (hr.injOn (s := ↑S))]
  exact (sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _).trans (spectral_disk g hg)

theorem sparse_correlation (L : I → Y →+ W) (f : I → W → ℂ) (g : Y → ℂ)
    (hf : ∀ i w, ‖f i w‖ ≤ 1) (hg : ∀ y, ‖g y‖ ≤ 1)
    (hi : Function.Injective (fun x => -combine L x))
    (S : Finset (I → Dual W)) (hs : ∀ x, fourier g (-combine L x) ≠ 0 → x ∈ S)
    (B : Finset I) (hb : Information S B)
    (r : I → ℝ) (hc : ∀ i ψ, ‖fourier (f i) ψ‖ ^ 2 ≤ Real.exp (-r i)) :
    ‖𝔼 y, (∏ i, f i (L i y)) * g y‖ ^ 2 ≤ Real.exp (-(∑ i ∈ Bᶜ, r i)) := by
  rw [product_correlation, ← sum_subset (subset_univ S)
    (fun x _ hx => mul_eq_zero_of_right _ (not_ne_iff.mp (mt (hs x) hx)))]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simp only [norm_mul]
  refine (sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
  refine (mul_le_of_le_one_right (sum_nonneg fun _ _ => sq_nonneg _)
    (partial_parseval S g hg _ hi)).trans ?_
  rw [← sum_neg_distrib, Real.exp_sum]
  exact constrained_mass f hf _ (fun _ => (Real.exp_pos _).le) hc hb

private lemma double_charge (A : Finset I)
    [DecidableEq (↥(Aᶜ : Finset I))] (B : Finset (↥(Aᶜ : Finset I)))
    (r : I → ℝ) (δ : ℝ) (hδ : 0 ≤ δ) (hr : ∀ i, r i ≤ δ)
    {k : ℕ} (hA : A.card ≤ k) (hB : B.card ≤ k) :
    -(∑ i ∈ Bᶜ, r i) ≤ 2 * k * δ + -(∑ i, r i) := by
  have hs (D : Finset I) (hd : D.card ≤ k) : ∑ i ∈ D, r i ≤ k * δ := by
    refine (sum_le_card_nsmul _ _ δ (fun i _ => hr i)).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hd) hδ
  have ht : ∑ i ∈ B, r i ≤ k * δ := by
    refine (sum_le_card_nsmul _ (fun i : ↥(Aᶜ : Finset I) => r i) δ
      (fun i _ => hr i)).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hB) hδ
  have he := sum_add_sum_compl B (fun i => r i)
  rw [show (∑ i : ↥(Aᶜ : Finset I), r i) = ∑ i ∈ Aᶜ, r i from Aᶜ.sum_attach r] at he
  linarith [hs A hA, sum_add_sum_compl A r]

/-- The relation code is the full kernel of the character sum map.
The parameter k is a bound on its size in bits. -/
theorem relation_slice (L : I → Y →+ W) (f : I → W → ℂ)
    (hf : ∀ i w, ‖f i w‖ ≤ 1) (K : Finset (I → Dual W))
    (hK : ∀ x, x ∈ K ↔ combine L x = 0) {k : ℕ} (hc : K.card ≤ 2 ^ k)
    (r : I → ℝ) (δ : ℝ) (hδ : 0 ≤ δ) (hr : ∀ i, r i ≤ δ)
    (hp : ∀ i ψ, ‖fourier (f i) ψ‖ ^ 2 ≤ Real.exp (-r i)) :
    ‖𝔼 y, ∏ i, f i (L i y)‖ ^ 2 ≤ Real.exp (2 * k * δ + -(∑ i, r i)) := by
  classical
  have hsub : ∀ a ∈ K, ∀ b ∈ K, a - b ∈ K := by
    intro a ha b hb
    rw [hK, combine_sub, (hK a).mp ha, (hK b).mp hb, sub_self]
  obtain ⟨A, hA, ia⟩ := small_information k K hsub hc
  let _ : DecidableEq (↥(Aᶜ : Finset I)) := LinearOrder.toDecidableEq
  let S := K.image (fun x (i : ↥(Aᶜ : Finset I)) => x i)
  have hsub' : ∀ a ∈ S, ∀ b ∈ S, a - b ∈ S := by
    intro a ha b hb
    obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hb
    exact mem_image.mpr ⟨x - y, hsub _ hx _ hy, rfl⟩
  obtain ⟨B,hB,ib⟩ := small_information k S hsub' (card_image_le.trans hc)
  let g (y : Y) := ∏ i : A, f i (L i y)
  have hg : ∀ y, ‖g y‖ ≤ 1 := by
    intro y
    rw [show g y = _ from rfl, norm_prod]
    exact prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => hf i _)
  have he (y) : (∏ i, f i (L i y)) =
      (∏ i : ↥(Aᶜ : Finset I), f i (L i y)) * g y := by
    rw [← prod_mul_prod_compl A (fun i => f i (L i y)), mul_comm]
    exact congrArg₂ (· * ·) (Aᶜ.prod_attach _).symm (A.prod_attach _).symm
  simp_rw [he]
  refine (sparse_correlation (fun i : ↥(Aᶜ : Finset I) => L i) (fun i => f i) g
    (fun i => hf i) hg (combine_injective L K hK ia)
    S (fun x hx => mem_image.mpr (pivot_projection L f K hK A x hx)) B ib
    (fun i => r i) (fun i => hp i)).trans ?_
  exact Real.exp_le_exp.mpr (double_charge A B r δ hδ hr hA hB)

end
end PhasePrices.Transfer
