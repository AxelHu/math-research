import EntropyIncrements.Heat.Projection
import EntropyIncrements.Variance.Law

/-!
# A logarithmic estimate for a finite posterior

At an observation x the posterior second moment of the noise is at
most minus twice the logarithm of the unnormalized density. Using any
single contributing component therefore costs its self-information.
-/

noncomputable section
open Finset Filter Real
open scoped Topology

namespace EntropyIncrements.Gauss.Factors

theorem bell_log_bound (z : ℝ) {m : ℝ} (hm : 0 < m) :
    bell z * z^2 + bell z * (2*log m) ≤ 2*m - 2*bell z := by
  have h := Real.log_le_sub_one_of_pos (div_pos hm (bell_pos z))
  rw [log_div hm.ne' (bell_pos z).ne', show log (bell z) = -(z^2)/2 from log_exp _] at h
  have hh := mul_le_mul_of_nonneg_right h (bell_pos z).le
  rw [sub_mul,sub_mul,div_mul_cancel₀ _ (bell_pos z).ne'] at hh
  linarith only [hh]

variable {α : Type*} [Fintype α] (w Y : α → ℝ) (hw : ∀ i, 0 < w i) (hs : ∑ i, w i = 1)

include hw hs

theorem posterior_log (t x : ℝ) :
    posteriorSq w Y t x ≤ -2 * log (mix w Y t x) := by
  let m := mix w Y t x
  have hm : 0 < m := mix_pos w Y hw hs t x
  have ha (i : α) :
      w i * bell (x-exp t*Y i) * (exp t*Y i-x)^2 +
          w i * bell (x-exp t*Y i) * (2*log m) ≤
        w i * (2*m) - w i * bell (x-exp t*Y i) * 2 := by
    rw [sub_sq_comm (exp t*Y i) x]
    linarith only [mul_le_mul_of_nonneg_left
      (bell_log_bound (x-exp t*Y i) hm) (hw i).le]
  have h := sum_le_sum (s := univ) (fun i _ => ha i)
  rw [sum_add_distrib,sum_sub_distrib,← posteriorSq_mul_mix w Y hw hs,
    ← sum_mul, ← sum_mul, hs, ← sum_mul] at h
  change posteriorSq w Y t x * m + m * (2 * log m) ≤ 1*(2*m) - m*2 at h
  apply le_of_mul_le_mul_right _ hm
  change posteriorSq w Y t x * m ≤ -2*log m*m
  linarith only [h]

theorem sample_log (t : ℝ) (i : α) (g : ℝ) :
    sample w Y t i g ^ 2 ≤ g^2 - 2 * log (w i) := by
  refine (score_sq_le_posteriorSq w Y hw hs t _).trans ((posterior_log w Y hw hs t _).trans ?_)
  have hl := log_le_log (mul_pos (hw i) (bell_pos g)) (component_le_mix w Y hw t i g)
  rw [log_mul (hw i).ne' (bell_pos g).ne',show log (bell g) = -(g^2)/2 from log_exp _] at hl
  linarith only [hl]

end EntropyIncrements.Gauss.Factors
