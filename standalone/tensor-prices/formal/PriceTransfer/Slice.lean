module
public import PriceTransfer.Slots

@[expose] public section

/-!
# Deterministic affine slices

After choosing two pivot sets, the pivot factors are bounded functions
of a free variable z and a translate of z by a linear map of the
remaining slots. The estimate has no loss in the number of pivots.
-/

namespace PhasePrices.Transfer

noncomputable section
open Finset

open scoped BigOperators

variable {Z W I : Type*} [AddCommGroup Z] [Fintype Z]
    [AddCommGroup W] [Fintype W] [LinearOrder I] [Fintype I]

lemma translated_coefficient (a : W → ℂ) (χ : Dual W) :
    (𝔼 x, a x * χ x) = fourier a (-χ) := by
  simp [fourier, AddChar.neg_apply]

theorem translated_average (f : W → ℂ) (g h : Z → ℂ) (L : W →+ Z)
    (hg : ∀ z, ‖g z‖ ≤ 1) (hh : ∀ z, ‖h z‖ ≤ 1)
    (C : ℝ) (hc : 0 ≤ C) (hf : ∀ ψ, ‖fourier f ψ‖ ≤ C) :
    ‖𝔼 x, 𝔼 z, f x * (g (z + L x) * h z)‖ ≤ C := by
  have he : (𝔼 x, 𝔼 z, f x * (g (z + L x) * h z)) =
      ∑ χ, fourier f (-(χ.compAddMonoidHom L)) * (fourier g χ * fourier h (-χ)) := by
    simp_rw [← translated_coefficient]
    conv_lhs =>
      arg 2
      ext x
      arg 2
      ext z
      rw [← inversion g (z + L x)]
    simp only [sum_mul, mul_sum, expect_sum_comm]
    apply sum_congr rfl
    intro χ _
    rw [mul_expect, Fintype.expect_mul_expect]
    apply expect_congr rfl
    intro x _
    apply expect_congr rfl
    intro z _
    rw [AddChar.map_add_eq_mul, AddChar.compAddMonoidHom_apply]
    ring
  have hcs : ∑ χ, ‖fourier g χ‖ * ‖fourier h (-χ)‖ ≤ 1 := by
    have hh' : ∑ χ, ‖fourier h (-χ)‖ ^ 2 ≤ 1 :=
      (Equiv.sum_comp (Equiv.neg (Dual Z)) (fun χ => ‖fourier h χ‖ ^ 2)).trans_le
        (spectral_disk h hh)
    apply le_of_sq_le_sq _ zero_le_one
    refine (sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
    rw [one_pow]
    exact (mul_le_of_le_one_left (sum_nonneg fun _ _ => sq_nonneg _) (spectral_disk g hg)).trans hh'
  rw [he]
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_of_le_one_right hc hcs))
  rw [mul_sum]
  exact sum_le_sum fun χ _ => by simp only [norm_mul]; gcongr; apply hf

/-- The general slice bound in free coordinates. The number of free
slots may be zero; this also covers a slice consisting of one point. -/
theorem slice_product (a : I → W → ℂ) (g h : Z → ℂ) (L : (I → W) →+ Z)
    (hg : ∀ z, ‖g z‖ ≤ 1) (hh : ∀ z, ‖h z‖ ≤ 1)
    (C : I → ℝ) (hc : ∀ i, 0 ≤ C i) (ha : ∀ i ψ, ‖fourier (a i) ψ‖ ≤ C i) :
    ‖𝔼 x, 𝔼 z, many a x * (g (z + L x) * h z)‖ ≤ ∏ i, C i := by
  refine translated_average _ _ _ _ hg hh _ (prod_nonneg fun i _ => hc i) ?_
  intro ψ
  obtain ⟨χ, rfl⟩ := (familyDual (W := W) (I := I)).surjective ψ
  rw [fourier_many, norm_prod]
  exact prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ha _ _

lemma near_one_peak (a : W → ℂ) {ε : ℝ} (h : ∀ x, ‖a x - 1‖ ≤ ε)
    (he : 2 * ε ≤ 1) (ψ : Dual W) : ‖fourier a ψ‖ ≤ ‖𝔼 x, a x‖ := by
  classical
  by_cases hp : ψ = 0
  · simp [hp, fourier]
  have hε : 0 ≤ ε := (norm_nonneg _).trans (h 0)
  have hsmall : ‖fourier a ψ‖ ≤ ε := by
    apply le_of_sq_le_sq _ hε
    exact (single_le_sum (f := fun t => ‖fourier a t‖ ^ 2) (fun _ _ => sq_nonneg _)
      (mem_erase.mpr ⟨hp, mem_univ ψ⟩)).trans (spectral_small a h)
  have hmean : ‖(𝔼 x, a x) - 1‖ ≤ ε := by
    have hx : (𝔼 x, a x) - 1 = 𝔼 x, (a x - 1) := by rw [expect_sub_distrib, Fintype.expect_const]
    rw [hx]
    exact (le_of_sq_le_sq
      ((mean_square (fun x => a x - 1)).trans
        (expect_le univ_nonempty fun x _ => pow_le_pow_left₀ (norm_nonneg _) (h x) 2)) hε)
  have ht' := norm_sub_norm_le (1 : ℂ) (𝔼 x, a x)
  rw [norm_sub_rev, norm_one] at ht'
  linarith

end
end PhasePrices.Transfer
