import WeightedSpectrum.FourCollision

/-! A rational test at the square-root tilt places the capped
scores of the example strictly below one at every positive length. -/

noncomputable section
namespace WeightedSpectrum.Four
open Finset

namespace System
variable (S : System) (p : Law)

theorem testSum_one_le :
    S.testSum p 1 1 (1/16) ≤ ∑ e ∈ alphabet, Real.sqrt (p.prob e * S.factor e) := by
  rw [S.testSum_density p 1 1, S.integrate_products, level_step 0]
  refine sum_le_sum fun e _ => ?_
  simp only [level, sum_singleton, weight_cons, weight_nil, mul_one]
  have hp := p.pos e
  have hr := S.factor_pos e
  have hg : p.prob e ≤ S.reference p 1 (S.output [e]) := by
    simpa only [weight_cons,weight_nil,mul_one] using
      (S.reference_ge p (w:=[e]) (n:=1) rfl rfl)
  rw [Dual.density, show (S.output [e]).1 = S.factor e by simp [output],
    show (1/16:ℝ)/(1/16+1/16) = 1/2 by norm_num,
    show (1+(1/16:ℝ)-1)/(1/16+1/16) = 1/2 by norm_num,
    Real.sqrt_eq_rpow, Real.mul_rpow hp.le hr.le, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hr.le _)
  refine (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos hp hg (show (1/2:ℝ)-1 ≤ 0 by norm_num)) hp.le).trans_eq ?_
  rw [Real.rpow_sub_one hp.ne',mul_div_cancel₀ _ hp.ne']

theorem strong_lt_one_of_test (ht : S.testSum p 1 1 (1/16) < 1) {n : ℕ} (hn : 0 < n) :
    S.strong p n < 1 := by
  have hx : (1/16:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨by norm_num,by norm_num⟩
  refine (S.strict_test p hn).mpr ⟨_,hx,?_⟩
  induction n, hn using Nat.le_induction with
  | base => exact ht
  | succ k _ ih =>
    exact (S.testSum_product p 1 hx k 1).trans_lt
      ((mul_lt_of_lt_one_right (S.testSum_pos p k 1 _) ht).trans ih)

end System

namespace Example

theorem square_bound (e : Letter) : law.prob e * model.factor e < (1/4:ℝ)^2 := by
  cases e <;> norm_num [law,prob,pL,pH,pM,m_val,System.factor,model,System.b]

theorem square_test : model.testSum law 1 1 (1/16) < 1 := by
  have ht : ∑ _e ∈ alphabet, (1/4:ℝ) = 1 := by rw [alphabet_sum]; norm_num
  refine (model.testSum_one_le law).trans_lt ?_
  refine lt_of_lt_of_eq (sum_lt_sum_of_nonempty ⟨Letter.high,mem_alphabet _⟩ ?_) ht
  intro e _
  exact (Real.sqrt_lt' (by norm_num : (0:ℝ) < 1/4)).mpr (square_bound e)

theorem below_cap {n : ℕ} (hn : 0 < n) : model.strong law n < 1 :=
  model.strong_lt_one_of_test law square_test hn

end Example
end WeightedSpectrum.Four
