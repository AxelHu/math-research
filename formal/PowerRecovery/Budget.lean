import PowerRecovery.Weights

/-! The coefficient estimate needs only an upper bound for
the sum of all exponents. Repetitions and zero powers are allowed. -/

noncomputable section
namespace PowerRecovery

open Finset Real

variable {n : ℕ} {z : Fin n → ℝ} {d : ℝ}

theorem denominator_mean (hz : ∀ i, 0 ≤ z i) (hd : 0 ≤ d) (hs : ∑ i, z i ≤ n*d)
    {a : ℝ} (ha : 0 < a) : (denominator z).eval a ≤ (a+d)^n := by
  have hp := add_pos_of_pos_of_nonneg ha hd
  have h (i) : a+z i ≤ (a+d) * exp ((z i-d)/(a+d)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_one_le_exp _) hp.le)
    rw [mul_add, mul_div_cancel₀ _ hp.ne']
    linarith
  have he : ∑ i, (z i-d)/(a+d) ≤ 0 := by
    rw [← sum_div, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs) hp.le
  rw [denominator_eval]
  refine (prod_le_prod (s := univ) (fun i _ => add_nonneg ha.le (hz i))
    (fun i _ => h i)).trans ?_
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, ← exp_sum]
  exact mul_le_of_le_one_right (by positivity) (exp_le_one_iff.mpr he)

end PowerRecovery
