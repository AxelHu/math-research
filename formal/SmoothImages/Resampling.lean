import SmoothImages.Functional

noncomputable section

open Real

namespace SmoothImages

variable {ι : Type*} [Fintype ι]

variable {p W : ι → ℝ}

theorem av_add (p X Y : ι → ℝ) :
    av p (fun i => X i + Y i) = av p X + av p Y := by
  simp only [av, mul_add, Finset.sum_add_distrib]

theorem av_log_le (hp : ∀ i, 0 < p i) (hs : ∑ i, p i = 1)
    (hW : ∀ i, 0 < W i) : av p (fun i => log (W i)) ≤ log (av p W) := by
  have hw := av_pos hp hs hW
  have h (i : ι) : log (W i) - log (av p W) ≤ W i * (av p W)⁻¹ - 1 := by
    rw [← log_div (hW i).ne' hw.ne', ← div_eq_mul_inv]
    exact log_le_sub_one_of_pos (div_pos (hW i) hw)
  have hsum := av_le hp h
  rw [av_sub, av_const hs, av_sub, av_const hs, av_mul, mul_inv_cancel₀ hw.ne',
    sub_self] at hsum
  exact sub_nonpos.mp hsum

theorem independent_swap (p : ι → ℝ) (F : ι → ι → ℝ) :
    av p (fun i => av p (fun j => F j i)) = av p (fun i => av p (F i)) :=
  (av_swap p p F).symm

/-- Resampling once bounds the entropy by an average of pair differences. -/
theorem functional_pair (hp : ∀ i, 0 < p i) (hs : ∑ i, p i = 1)
    (hW : ∀ i, 0 < W i) :
    2 * functional p W ≤
      av p (fun i => av p (fun j => (W j - W i) * (log (W j) - log (W i)))) := by
  let A (i j : ι) := W i * (log (W i) - log (W j))
  have h : functional p W ≤ av p (fun i => av p (A i)) := by
    rw [functional_def]
    apply av_le hp
    intro i
    dsimp [A]
    rw [mul_av, av_sub, av_const hs]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left (av_log_le hp hs hW) _) (hW i).le
  have hE : ∀ i j, (W j - W i) * (log (W j) - log (W i)) = A j i + A i j := by
    intro i j
    dsimp [A]
    ring
  simp_rw [hE, av_add]
  rw [independent_swap p A]
  linarith

/-- Only upward changes of the statistic appear in the exponential moment. -/
def upward (L x y : ℝ) : ℝ := exp (L * max (y - x) 0) * max (y - x) 0 ^ 2

private theorem exp_step {z k : ℝ} (hk : 0 ≤ k) (hz : z ≤ k) :
    (exp z - 1) * z ≤ exp k * z ^ 2 := by
  rcases le_total 0 z with h | h
  · have ha := mul_le_mul_of_nonneg_left (add_one_le_exp (-z)) (exp_pos z).le
    rw [← exp_add, add_neg_cancel, exp_zero] at ha
    have hb := mul_le_mul_of_nonneg_right (show exp z - 1 ≤ exp z * z by linarith) h
    have hc := mul_le_mul_of_nonneg_right (exp_le_exp.mpr hz) (sq_nonneg z)
    linarith
  · have ha := mul_le_mul_of_nonpos_right (add_one_le_exp z) h
    have hb := mul_le_mul_of_nonneg_right (one_le_exp_iff.mpr hk) (sq_nonneg z)
    linarith

private theorem step_le {t L x y : ℝ} (ht : |t| ≤ L) (h : x ≤ y) :
    (exp (t * y) - exp (t * x)) * (log (exp (t * y)) - log (exp (t * x))) ≤
      t ^ 2 * (exp (t * x) * upward L x y + exp (t * y) * upward L y x) := by
  have hz := mul_le_mul_of_nonneg_right ((le_abs_self t).trans ht) (sub_nonneg.mpr h)
  have hk := mul_nonneg ((abs_nonneg t).trans ht) (sub_nonneg.mpr h)
  have he := mul_le_mul_of_nonneg_left (exp_step hk hz) (exp_pos (t * x)).le
  rw [log_exp, log_exp, upward, upward, max_eq_left (sub_nonneg.mpr h),
    max_eq_right (sub_nonpos.mpr h)]
  have hx : exp (t * y) = exp (t * x) * exp (t * (y - x)) := by
    rw [← exp_add]
    congr 1
    ring
  rw [hx]
  linarith

theorem step (t L x y : ℝ) (ht : |t| ≤ L) :
    (exp (t * y) - exp (t * x)) * (log (exp (t * y)) - log (exp (t * x))) ≤
      t ^ 2 * (exp (t * x) * upward L x y + exp (t * y) * upward L y x) := by
  rcases le_total x y with h | h
  · exact step_le ht h
  · rw [add_comm]
    linarith [step_le ht h]

end SmoothImages
