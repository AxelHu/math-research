import CoordinateLaws.OrderCandidates

/-! Test a fixed candidate against a proposed loss L. Its superlevel
test is a sum of exponentials of affine functions. A supporting line
at q determines a direction in which the loss cannot decrease. -/

noncomputable section

namespace CoordinateLaws.Optimal
open Finset Real
variable {ι : Type*} [Fintype ι]

def gap (c d : ι → ℕ) (q : ℝ) := pressure q c - score q c d

def exponent (c d : ι → ℕ) (L q : ℝ) (i : ι) :=
  q * log (c i : ℝ) - logValue q d - (1 + q) * L

def testSum (c d : ι → ℕ) (L q : ℝ) := ∑ i, exp (exponent c d L q i)

def slopeSum (c d : ι → ℕ) (L q : ℝ) :=
  ∑ i, exp (exponent c d L q i) * (log (c i : ℝ) - meanLog d - L)

theorem testSum_eq (c d : ι → ℕ) (L q : ℝ) :
    testSum c d L q = moment q c / exp (logValue q d + (1 + q) * L) := by
  simp only [testSum, exponent, sub_sub, exp_sub, div_eq_mul_inv, moment, sum_mul]

theorem le_gap_iff [Nonempty ι] (c d : ι → ℕ) (L : ℝ) {q : ℝ} (hq : 0 ≤ q) :
    L ≤ gap c d q ↔ 1 ≤ testSum c d L q := by
  rw [testSum_eq, le_div_iff₀ (exp_pos _), one_mul,
    ← le_log_iff_exp_le (moment_pos q c), gap, pressure, score_eq,
    ← sub_div, le_div_iff₀ (by positivity : 0 < 1 + q), logValue]
  constructor <;> intro h <;> linarith only [h]

theorem testSum_at_gap [Nonempty ι] (c d : ι → ℕ) {q : ℝ} (hq : 0 ≤ q) :
    testSum c d (gap c d q) q = 1 := by
  have h : logValue q d + (1 + q) * gap c d q = log (moment q c) := by
    rw [gap, pressure, score_eq, ← sub_div,
      mul_div_cancel₀ _ (by positivity : 1 + q ≠ 0), logValue]
    ring
  rw [testSum_eq, h, exp_log (moment_pos q c), div_self (moment_pos q c).ne']

theorem tangent_sum (c d : ι → ℕ) (L q t : ℝ) :
    testSum c d L q + slopeSum c d L q * (t - q) ≤ testSum c d L t := by
  rw [testSum, slopeSum, sum_mul, ← sum_add_distrib, testSum]
  apply sum_le_sum
  intro i _
  refine le_trans (le_of_eq ?_) (tangent (exponent c d L q i) (exponent c d L t i))
  unfold exponent logValue
  ring

theorem gap_step [Nonempty ι] (c d : ι → ℕ) {q t : ℝ} (hq : 0 ≤ q) (ht : 0 ≤ t)
    (h : 0 ≤ slopeSum c d (gap c d q) q * (t - q)) : gap c d q ≤ gap c d t := by
  have hs := tangent_sum c d (gap c d q) q t
  rw [testSum_at_gap c d hq] at hs
  exact (le_gap_iff c d _ ht).mpr ((le_add_of_nonneg_right h).trans hs)

theorem positive_slope [Nonempty ι] {q : ℝ} (hq : 0 ≤ q) {c d : ι → ℕ}
    (hc : ∀ i, 0 < c i) (hd : Feasible c d)
    (hs : 0 < slopeSum c d (gap c d q) q) :
    ∃ e ∈ pool c, meanLog d < meanLog e := by
  obtain ⟨e, he, hbig⟩ := largest_slope hc
  refine ⟨e, he, ?_⟩
  by_contra! hle
  have hgap : 0 ≤ gap c d q := sub_nonneg.mpr ((extract hc hq).1 _ hd.2 hd.1)
  apply (not_le_of_gt hs)
  apply sum_nonpos
  intro i _
  exact mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le
    (sub_nonpos.mpr ((sub_nonpos.mpr ((hbig i).trans hle)).trans hgap))

end CoordinateLaws.Optimal
