import CoordinateLaws.Table

noncomputable section

open Finset Real

namespace CoordinateLaws

variable {ι : Type*} [Fintype ι]

/-- The tangent to the exponential has the right average at the mean. -/
theorem tangent_mass {d : ι → ℕ} (hd : 0 < mass d) (b : ℝ) :
    ∑ i, (d i : ℝ) * (1 + b * log (d i) - b * meanLog d) = mass d := by
  calc
    _ = ∑ i, ((d i : ℝ) + b * ((d i : ℝ) * log (d i)) -
          b * meanLog d * (d i : ℝ)) := by
      apply sum_congr rfl
      intro i _
      ring
    _ = mass d + b * (∑ i, (d i : ℝ) * log (d i)) -
          b * meanLog d * mass d := by
      rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum]
      rfl
    _ = _ := by rw [← meanLog_mul hd]; ring

theorem tangent_count {c d : ℕ} {q : ℝ} (hq : 0 ≤ q)
    (hd : d ≤ c) (a : ℝ) :
    exp a * ((d : ℝ) * (1 + (q - 1) * log d - a)) ≤ exp (q * log c) := by
  by_cases hz : d = 0
  · simp only [hz, Nat.cast_zero, zero_mul, mul_zero]
    exact (exp_pos _).le
  have hd' : 0 < (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hz
  calc
    _ = (d : ℝ) * (exp a * (1 + (q - 1) * log d - a)) := by ring
    _ ≤ (d : ℝ) * exp ((q - 1) * log d) :=
      mul_le_mul_of_nonneg_left (tangent _ _) hd'.le
    _ = exp (q * log d) := (exp_count (Nat.pos_of_ne_zero hz) q).symm
    _ ≤ _ := exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (log_le_log hd' (by exact_mod_cast hd)) hq)

/-- No subtable can give a line above the true normalized log moment. -/
theorem score_le_pressure [Nonempty ι] {c d : ι → ℕ} {q : ℝ} (hq : 0 ≤ q)
    (hd : 0 < mass d) (hsub : ∀ i, d i ≤ c i) :
    score q c d ≤ pressure q c := by
  rw [score_eq, pressure]
  apply div_le_div_of_nonneg_right _ (by positivity)
  gcongr ?_ - _
  apply (le_log_iff_exp_le (moment_pos q c)).2
  rw [exp_add, exp_log hd, mul_comm]
  nth_rw 1 [← tangent_mass hd (q - 1)]
  rw [mul_sum]
  exact sum_le_sum fun i _ => tangent_count hq (hsub i) _

end CoordinateLaws
