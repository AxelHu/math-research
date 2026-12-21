import CriticalAbsorption.Reserve
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Summability of the family budget

At any fixed logarithmic level the reserve beats the corridor error,
the logarithmic mark cutoff, and any fixed multiple of log n.
-/

namespace CriticalAbsorption.Hierarchy

open Real Filter Topology

noncomputable section

theorem clock_comparison (r : ℕ) : ∀ᶠ x in atTop, clock (r+1) x ≤ log x := by
  induction r with
  | zero => exact Eventually.of_forall fun _ ↦ le_rfl
  | succ r ih =>
    filter_upwards [ih,(clock_unbounded (r+1)).eventually (eventually_ge_atTop 0)]
      with x h hp
    exact (Real.log_le_self hp).trans h

theorem speed_comparison (r : ℕ) :
    ∀ᶠ x in atTop, 1 ≤ x * (log x)^r * speed (r+1) x := by
  induction r with
  | zero =>
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    simp [speed,clock,hx.ne']
  | succ r ih =>
    filter_upwards [ih,clock_comparison r,
        (clock_unbounded (r+1)).eventually (eventually_gt_atTop 0)]
      with x h hlog hc
    rw [speed, ← mul_div_assoc, le_div_iff₀ hc, one_mul, pow_succ]
    have hl := hc.le.trans hlog
    linarith only [hlog,mul_le_mul_of_nonneg_right h hl]

theorem speed_squared (r : ℕ) :
    ∀ᶠ x in atTop, 1 ≤ x^3 * speed (r+1) x ^ 2 := by
  have ht : Tendsto (fun x ↦ log x ^ (r*2) / x) atTop (𝓝 0) := by
    simpa using tendsto_pow_log_div_mul_add_atTop 1 0 (r*2) one_ne_zero
  filter_upwards [speed_comparison r,eventually_gt_atTop (0:ℝ),
      ht.eventually_lt_const zero_lt_one] with x h hx he
  have hlog := (div_lt_iff₀ hx).mp he
  rw [pow_mul,one_mul] at hlog
  calc
    1 ≤ (x * (log x)^r * speed (r+1) x)^2 := one_le_pow₀ h
    _ = x^2 * (log x ^ r)^2 * speed (r+1) x ^ 2 := by ring
    _ ≤ x^2 * x * speed (r+1) x ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog.le
        (sq_nonneg _)) (sq_nonneg _)
    _ = _ := by ring

private theorem exponential_comparison {α : ℝ} (ha : α < 1) (K : ℝ) (n : ℕ) :
    ∀ᶠ x in atTop, K*x^n*exp (α*x/3) ≤ radius x := by
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (n : ℝ)
    ((1-α)/3) (by linarith)).const_mul K
  rw [mul_zero] at ht
  filter_upwards [ht.eventually_lt_const zero_lt_one] with x h
  rw [Real.rpow_natCast] at h
  apply le_of_mul_le_mul_right _ (exp_pos (-(x/3)))
  rw [radius, mul_assoc, ← exp_add, ← exp_add,
    show x/3 + -(x/3) = 0 by ring, exp_zero,
    show α*x/3 + -(x/3) = -((1-α)/3)*x by ring, mul_assoc]
  exact h.le

theorem budget_eventually (r : ℕ) (I : ℝ → ℝ)
    (hI : ∀ᶠ x in atTop, HasDerivAt I (rate r x) x)
    {h α : ℝ} (hh : 0 < h) (ha : α < 1) (K P : ℝ) :
    ∀ᶠ x in atTop, -h * surplus r I x +
        K * radius x / x^4 + K * exp (α*x/3) ≤ -P*x := by
  obtain ⟨C,hC⟩ := reserve_bound r I hI
  filter_upwards [hC,speed_squared r,exponential_comparison ha K 4,
      exponential_comparison zero_lt_one (h*C) 4,exponential_comparison zero_lt_one P 5,
      eventually_gt_atTop (0:ℝ),eventually_ge_atTop ((K+3)/h)]
    with x hs hv hm hc hp hx ht
  simp only [zero_mul, zero_div, exp_zero, mul_one] at hc hp
  have hr : 0 < radius x := exp_pos _
  have hsur : radius x ≤ (surplus r I x + C) * x^3 := by
    unfold reserve at hs
    linarith only [mul_le_mul_of_nonneg_right hs (pow_nonneg hx.le 3),
      mul_le_mul_of_nonneg_left hv hr.le]
  apply le_of_mul_le_mul_right _ (pow_pos hx 4)
  rw [add_mul, add_mul, div_mul_cancel₀ _ (pow_ne_zero 4 hx.ne')]
  linarith only [hc,hp,hm,mul_le_mul_of_nonneg_left
    ((div_le_iff₀ hh).mp ht) hr.le,mul_le_mul_of_nonneg_right hsur (mul_pos hh hx).le]

def budget (r : ℕ) (I : ℝ → ℝ) (h K α : ℝ) (n : ℕ) :=
  let x := log n
  exp (-h * surplus r I x + K * radius x / x^4 + K * exp (α*x/3))

theorem budget_summable (r : ℕ) (I : ℝ → ℝ)
    (hI : ∀ᶠ x in atTop, HasDerivAt I (rate r x) x)
    {h α : ℝ} (hh : 0 < h) (ha : α < 1) (K : ℝ) :
    Summable (budget r I h K α) := by
  apply Summable.of_norm_bounded_eventually (Real.summable_one_div_nat_pow.mpr
    (show 1 < (2:ℕ) by decide))
  rw [Nat.cofinite_eq_atTop]
  have ht := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (budget_eventually r I hI hh ha K 2),
      eventually_gt_atTop (0:ℕ)] with n hn hn'
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn'
  rw [budget, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
  apply (exp_le_exp.mpr hn).trans_eq
  rw [neg_mul, exp_neg, one_div, show (2:ℝ) = (↑(2:ℕ) : ℝ) by norm_num,
    exp_nat_mul, Function.comp_apply, exp_log hp]

end

end CriticalAbsorption.Hierarchy
