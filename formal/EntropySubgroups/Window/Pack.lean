import EntropyIncrements.Simultaneous
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Closing a family of scalar window tests

Normalize the probabilities by the actual sum Φ. If Φ exceeds one,
the common extra length can be chosen as half the logarithm of any
value between one and Φ. Capping that value at exp 1 keeps the
conversion from log excess to ordinary excess uniform.
-/

open EntropyIncrements Finset Real
noncomputable section

namespace EntropySubgroups.Window

variable {B : Type*} [Fintype B] {lam D : B → ℝ} {E Φ t : ℝ}

private theorem shift_cost {x : ℝ} (hx : 0 ≤ x) :
    2 * x * exp x ≤ exp (2 * x) - 1 := by
  have hs := Real.self_le_sinh_iff.mpr hx
  rw [Real.sinh_eq] at hs
  have he : exp x * exp (-x) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [two_mul, Real.exp_add]
  linarith only [mul_le_mul_of_nonneg_left hs (exp_pos x).le, he]

private theorem normalized_test (hlam : ∀ j, 0 ≤ lam j) (hD : ∀ j, 0 ≤ D j)
    (hE : 0 ≤ E)
    (htest : ∀ P : Allocation lam, (∀ j, D j ≤ P.h j) →
      (∑ j, P.θ j * (P.h j * (1 - E * exp (P.h j)))) ≤ ∑ j, P.θ j * D j)
    (hsum : (∑ j, lam j * exp (-(2 * D j))) = Φ) (ht : 1 ≤ t) (htΦ : t ≤ Φ) :
    Φ * log t ≤ E * ((∑ j, lam j) * t - Φ) := by
  have ht0 := zero_lt_one.trans_le ht
  have hΦ := ht0.trans_le htΦ
  let θ (j : B) := lam j * exp (-(2 * D j)) * Φ⁻¹
  let h (j : B) := D j + log t / 2
  have hp (j : B) : 0 ≤ θ j :=
    mul_nonneg (mul_nonneg (hlam j) (exp_pos _).le) (inv_nonneg.mpr hΦ.le)
  have hn (j : B) : 0 ≤ h j := add_nonneg (hD j) (div_nonneg (log_nonneg ht) (by norm_num))
  have htotal : ∑ j, θ j = 1 := by
    unfold θ
    rw [← sum_mul, hsum, mul_inv_cancel₀ hΦ.ne']
  have hpay (j : B) : θ j * exp (2 * h j) * Φ = lam j * t := by
    have he : exp (-(2 * D j)) * exp (2 * D j) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    rw [show 2 * h j = 2 * D j + log t by unfold h; ring, Real.exp_add, Real.exp_log ht0]
    calc
      _ = lam j * t * (exp (-(2 * D j)) * exp (2 * D j)) * (Φ⁻¹ * Φ) := by
        unfold θ
        ring
      _ = _ := by rw [he, inv_mul_cancel₀ hΦ.ne', mul_one, mul_one]
  have hcap (j : B) : θ j * exp (2 * h j) ≤ lam j := by
    apply le_of_mul_le_mul_right _ hΦ
    rw [hpay]
    exact mul_le_mul_of_nonneg_left htΦ (hlam j)
  let P : Allocation lam := ⟨θ, h, hp, hn, htotal, hcap⟩
  have hupper : (∑ j, θ j * (h j * (1 - E * exp (h j)))) ≤ ∑ j, θ j * D j :=
    htest P (fun _ => le_add_of_nonneg_right (div_nonneg (log_nonneg ht) (by norm_num)))
  have heach (j : B) : θ j * log t ≤
      E * (θ j * exp (2 * h j) - θ j) +
        2 * (θ j * (h j * (1 - E * exp (h j))) - θ j * D j) := by
    have hx := mul_le_mul_of_nonneg_left (shift_cost (hn j)) (mul_nonneg hE (hp j))
    have hd : 2 * h j - 2 * D j = log t := by unfold h; ring
    linarith only [hx, congrArg (fun z : ℝ => θ j * z) hd]
  have hsum' := sum_le_sum (s := univ) (fun j _ => heach j)
  rw [← sum_mul, htotal, one_mul, sum_add_distrib, ← mul_sum, ← mul_sum,
    sum_sub_distrib, sum_sub_distrib, htotal] at hsum'
  have hlog : log t ≤ E * ((∑ j, θ j * exp (2 * h j)) - 1) := by
    linarith only [hsum', hupper]
  have hscale : (∑ j, θ j * exp (2 * h j)) * Φ = (∑ j, lam j) * t := by
    rw [sum_mul, sum_mul]
    exact sum_congr rfl (fun j _ => hpay j)
  have hfinal := mul_le_mul_of_nonneg_right hlog hΦ.le
  rw [mul_assoc, sub_mul, hscale, one_mul, mul_comm (log t)] at hfinal
  exact hfinal

/-- A common scalar comparison for allocations covering the deficits suffices.
The constant is independent of the total weight and the number of indices. -/
theorem packing_exp (hlam : ∀ j, 0 ≤ lam j) (hD : ∀ j, 0 ≤ D j)
    (htotal : 1 ≤ ∑ j, lam j) (hE : 0 ≤ E)
    (htest : ∀ P : Allocation lam, (∀ j, D j ≤ P.h j) →
      (∑ j, P.θ j * (P.h j * (1 - E * exp (P.h j)))) ≤ ∑ j, P.θ j * D j) :
    (∑ j, lam j * exp (-(2 * D j))) ≤ 1 + exp 1 * E * ((∑ j, lam j) - 1) := by
  let Φ := ∑ j, lam j * exp (-(2 * D j))
  have hw := sub_nonneg.mpr htotal
  rcases le_total Φ 1 with hsmall | hΦ
  · exact hsmall.trans (le_add_of_nonneg_right (mul_nonneg (mul_nonneg (exp_pos _).le hE) hw))
  have hΦ0 := zero_lt_one.trans_le hΦ
  rcases le_total Φ (exp 1) with hlo | hhi
  · have ht := normalized_test hlam hD hE htest rfl hΦ le_rfl
    have hc := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos hΦ0) hΦ0.le
    rw [mul_sub, mul_one, mul_inv_cancel₀ hΦ0.ne'] at hc
    change Φ ≤ _
    linarith only [hc, ht, mul_le_mul_of_nonneg_right hlo (mul_nonneg hE hw)]
  · have ht := normalized_test hlam hD hE htest rfl
      (Real.one_le_exp_iff.mpr zero_le_one) hhi
    rw [Real.log_exp] at ht
    change Φ ≤ _
    linarith only [ht, mul_le_mul_of_nonneg_left hhi hE]

/-- An integer constant for direct use in error estimates. -/
theorem packing (hlam : ∀ j, 0 ≤ lam j) (hD : ∀ j, 0 ≤ D j)
    (htotal : 1 ≤ ∑ j, lam j) (hE : 0 ≤ E)
    (htest : ∀ P : Allocation lam, (∀ j, D j ≤ P.h j) →
      (∑ j, P.θ j * (P.h j * (1 - E * exp (P.h j)))) ≤ ∑ j, P.θ j * D j) :
    (∑ j, lam j * exp (-(2 * D j))) ≤ 1 + 3 * E * ((∑ j, lam j) - 1) := by
  apply (packing_exp hlam hD htotal hE htest).trans
  exact add_le_add_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right Real.exp_one_lt_three.le hE) (sub_nonneg.mpr htotal)) 1

end EntropySubgroups.Window
