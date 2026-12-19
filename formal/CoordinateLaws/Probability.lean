import CoordinateLaws.Infinity
import Mathlib.Analysis.SpecialFunctions.Pow.Real

noncomputable section

open Finset Real

namespace CoordinateLaws

variable {ι : Type*} [Fintype ι]

def prob (c : ι → ℕ) (i : ι) : ℝ := (c i : ℝ) / mass c

theorem prob_nonneg (c : ι → ℕ) (i : ι) : 0 ≤ prob c i := by
  unfold prob mass
  positivity

theorem prob_sum {c : ι → ℕ} (hc : 0 < mass c) : ∑ i, prob c i = 1 := by
  unfold prob
  simp_rw [div_eq_mul_inv]
  rw [← sum_mul, ← div_eq_mul_inv]
  exact div_self hc.ne'

theorem entropy_eq {d : ι → ℕ} (hd : 0 < mass d) :
    entropy d = - ∑ i, prob d i * log (prob d i) := by
  have h : ∀ i, prob d i * log (prob d i) =
      ((d i : ℝ) * log (d i) - (d i : ℝ) * log (mass d)) / mass d := by
    intro i
    by_cases hz : d i = 0
    · simp [prob, hz]
    rw [prob, log_div (by exact_mod_cast hz) hd.ne']
    ring
  simp_rw [h]
  simp_rw [div_eq_mul_inv]
  rw [← sum_mul, ← div_eq_mul_inv, sum_sub_distrib, ← meanLog_mul hd, ← sum_mul]
  change _ = - ((meanLog d * mass d - mass d * log (mass d)) / mass d)
  unfold entropy
  field_simp
  ring

theorem probability_moment [Nonempty ι] {c : ι → ℕ} (hc : ∀ i, 0 < c i) (q : ℝ) :
    ∑ i, prob c i ^ q = moment q c * exp (-(q * log (mass c))) := by
  obtain ⟨j⟩ := ‹Nonempty ι›
  have hm := mass_pos (hc j)
  rw [moment, sum_mul]
  apply sum_congr rfl
  intro i _
  have hpos : 0 < (c i : ℝ) := by exact_mod_cast hc i
  rw [prob, rpow_def_of_pos (div_pos hpos hm), log_div hpos.ne' hm.ne', ← exp_add]
  congr 1
  ring

theorem pressure_eq [Nonempty ι] {c : ι → ℕ} (hc : ∀ i, 0 < c i) (q : ℝ) :
    pressure q c = log (∑ i, prob c i ^ q) / (1 + q) := by
  rw [pressure, probability_moment hc, log_mul (moment_pos q c).ne' (exp_pos _).ne',
    log_exp, sub_eq_add_neg]

theorem score_prob {c d : ι → ℕ} (hc : 0 < mass c) (hd : 0 < mass d) (q : ℝ) :
    score q c d =
      ((1 - q) * (- ∑ i, prob d i * log (prob d i)) +
        q * log (mass d / mass c)) / (1 + q) := by
  rw [score, entropy_eq hd, log_div hd.ne' hc.ne']

end CoordinateLaws
