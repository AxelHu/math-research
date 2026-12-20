import SpectralThresholds.Messages
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! A sharp pointwise bound for the positive information surplus. -/

noncomputable section
namespace SpectralThresholds
open Real

def surplus (p q : ℝ) := max (information p - information q) 0
def factor (β : ℝ) := β ^ β * exp (-β)

lemma surplus_nonneg (p q : ℝ) : 0 ≤ surplus p q := le_max_right _ _

theorem surplus_bound {p q β : ℝ} (hp : 0 < p) (hq : 0 < q) (hb : 0 < β) :
    p * surplus p q ^ β ≤ factor β * q := by
  have hh : surplus p q = max (log q - log p) 0 := by
    unfold surplus information
    congr 1
    ring
  rw [hh]
  rcases le_total (log q - log p) 0 with h|h
  · rw [max_eq_right h, Real.zero_rpow hb.ne', mul_zero]
    unfold factor
    positivity
  rw [max_eq_left h]
  let x := log q - log p
  have hl : x ≤ β * exp (x/β-1) := by
    apply (div_le_iff₀' hb).mp
    simpa using add_one_le_exp (x/β-1)
  apply (mul_le_mul_of_nonneg_left (rpow_le_rpow h hl hb.le) hp.le).trans
  rw [Real.mul_rpow hb.le (exp_pos _).le, ← Real.exp_mul, sub_mul, div_mul_cancel₀ _ hb.ne',
    one_mul, sub_eq_add_neg x β, exp_add]
  change p * (β ^ β * (exp (log q - log p) * exp (-β))) ≤ factor β * q
  rw [exp_sub, exp_log hp, exp_log hq, factor]
  have eq : p * (q / p) = q := mul_div_cancel₀ q hp.ne'
  exact le_of_eq (by
    calc
      _ = β ^ β * exp (-β) * (p * (q / p)) := by ring
      _ = _ := by rw [eq])

end SpectralThresholds
