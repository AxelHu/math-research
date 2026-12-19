import CoordinateLaws.Minorant
import CoordinateLaws.Deviation

noncomputable section

open Finset Real

namespace CoordinateLaws

variable {ι : Type*} [Fintype ι]

/-- Number of dyadic levels times the single-bin factor, on the log scale. -/
def extractionError (c : ι → ℕ) : ℝ := log (2 * (bins c : ℝ))

theorem pressure_le_of_moment [Nonempty ι] {c d : ι → ℕ} {q : ℝ}
    (hq : 0 ≤ q) (hd : 0 < mass d)
    (hm : moment q c ≤ (bins c : ℝ) *
      (mass d * exp ((q - 1) * meanLog d + (1 + q) * log 2))) :
    pressure q c ≤ score q c d + extractionError c := by
  have hb : (1 : ℝ) ≤ bins c := by exact_mod_cast bins_pos c
  have hbp : (0 : ℝ) < bins c := by linarith
  have hl := log_le_log (moment_pos q c) hm
  rw [log_mul hbp.ne' (by positivity), log_mul hd.ne' (exp_pos _).ne', log_exp] at hl
  rw [score_eq, pressure, extractionError, log_mul (by norm_num) hbp.ne']
  have hq' : 0 < 1 + q := by positivity
  rw [div_le_iff₀ hq', add_mul, div_mul_cancel₀ _ hq'.ne']
  linarith [mul_nonneg hq (log_nonneg hb)]

/-- Finite-order extraction. The row bound and its error do not depend
on the order, even though the witnessing dyadic slice may depend on it. -/
theorem extract [Nonempty ι] {c : ι → ℕ} (hc : ∀ i, 0 < c i)
    {q : ℝ} (hq : 0 ≤ q) :
    (∀ d : ι → ℕ, 0 < mass d → (∀ i, d i ≤ c i) → score q c d ≤ pressure q c) ∧
    ∃ k : ℕ, 0 < mass (slice c k) ∧ (∀ i, slice c k i ≤ c i) ∧
       pressure q c ≤ score q c (slice c k) + extractionError c := by
  refine ⟨fun _ hd hs => score_le_pressure hq hd hs, ?_⟩
  obtain ⟨k, hd, hk⟩ := heavy_slice hc q
  refine ⟨k, hd, slice_le c k, pressure_le_of_moment hq hd ?_⟩
  exact hk.trans (mul_le_mul_of_nonneg_left (contribution_le hq hc hd) (Nat.cast_nonneg _))

end CoordinateLaws
