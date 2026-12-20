import SpectralThresholds.Surplus

/-! A finite decoding inequality for every positive real moment. -/

noncomputable section
namespace SpectralThresholds
open Finset

variable {A M : Type*} [Fintype A] [Fintype M]

theorem decoding_moment [DecidableEq A]
    (p : A → ℝ) (q : M → ℝ) (w : M → A → ℝ) (D : M → A)
    (hp : ∀ x, 0 < p x) (hprob : ∀ x, p x ≤ 1) (hq : ∀ m, 0 < q m) (hqsum : ∑ m, q m = 1)
    (hw : ∀ m x, 0 ≤ w m x) (hx : ∀ x, ∑ m, w m x = p x)
    {β I : ℝ} (hb : 0 < β) (hI : ∀ x, information (p x) ≤ I) :
    ∑ m, ∑ x, w m x * surplus (p x) (q m) ^ β ≤
      factor β + (∑ m, ∑ x, if x = D m then 0 else w m x) * I ^ β := by
  have hq' (m : M) : 0 ≤ information (q m) := by
    apply neg_nonneg.mpr
    apply Real.log_nonpos (hq m).le
    rw [← hqsum]
    exact single_le_sum (f := q) (fun i _ => (hq i).le) (mem_univ m)
  have hbound (m x) : w m x * surplus (p x) (q m) ^ β ≤
      (if x = D m then factor β * q m else 0) +
      (if x = D m then 0 else w m x * I ^ β) := by
    by_cases h : x = D m
    · rw [if_pos h, if_pos h, add_zero]
      have hx' : w m x ≤ p x := by
        rw [← hx x]
        exact single_le_sum (f := fun i => w i x) (fun i _ => hw i x) (mem_univ m)
      exact (mul_le_mul_of_nonneg_right hx'
        (Real.rpow_nonneg (surplus_nonneg _ _) _)).trans (surplus_bound (hp x) (hq m) hb)
    · rw [if_neg h, if_neg h, zero_add]
      apply mul_le_mul_of_nonneg_left _ (hw m x)
      apply Real.rpow_le_rpow (surplus_nonneg _ _) _ hb.le
      have h0 : 0 ≤ information (p x) := by
        apply neg_nonneg.mpr
        apply Real.log_nonpos (hp x).le
        exact hprob x
      exact max_le ((sub_le_self _ (hq' _)).trans (hI x)) (h0.trans (hI x))
  have hh := sum_le_sum (s := univ) (fun m _ =>
    sum_le_sum (s := univ) (fun x _ => hbound m x))
  simpa only [sum_add_distrib, sum_ite_eq', mem_univ, if_true, ← mul_sum, hqsum,
    mul_one, sum_mul, ite_mul, zero_mul] using hh

end SpectralThresholds
