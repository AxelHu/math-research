import EntropySubgroups.Heat.UpperNoise

/-!
# An entropy bound for signals contained in a short arc

The tangent bound for the logarithm compares each pair of real Gaussian
lifts with its pair of wrapped densities. The affine correction cancels
on summing over lifts. The only remaining linear term has zero integral,
so the full Gaussian cost of a shift is an upper bound on the circle.
-/

noncomputable section

open Finset MeasureTheory Real
open EntropySubgroups.Circle

namespace EntropySubgroups.Heat

private theorem tangent {a b A B : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hA : 0 < A) (hB : 0 < B) :
    a * (log A - log B) ≤ a * (log a - log b) + (A / B * b - a) := by
  have h := log_le_sub_one_of_pos (show 0 < A / B * b / a by positivity)
  rw [log_div (by positivity) ha.ne', log_mul (by positivity) hb.ne',
    log_div hA.ne' hB.ne'] at h
  have he := mul_le_mul_of_nonneg_right h ha.le
  rw [sub_mul _ (1 : ℝ), div_mul_cancel₀ _ ha.ne', one_mul] at he
  linarith only [he]

/-- Log-sum comparison before integrating. The linear term records the
negative standard noise carried by the first weighted kernel. -/
theorem kernel_log_shift (t x y : ℝ) :
    k t x * (log (k t x) - log (k t (x + y))) ≤
      (exp t * y)^2 / 2 * k t x - exp t * y * k₁ t x := by
  let a := exp t * y
  let A := k t x
  let B := k t (x + y)
  let u := fun n : ℤ => line t (x + n)
  let v := fun n : ℤ => line t (x + y + n)
  let r := fun n : ℤ => u n * (-(exp t * (x + n)))
  have hu : Summable u := k_summable t x
  have hv : Summable v := k_summable t (x + y)
  have hr : Summable r := k₁_summable t x
  have h (n : ℤ) : u n * (log A - log B) ≤
      (a^2 / 2 * u n - a * r n) + (A / B * v n - u n) := by
    refine (tangent (line_pos t (x + n)) (line_pos t (x + y + n))
      (k_pos t x) (k_pos t (x + y))).trans ?_
    change u n * (log (u n) - log (v n)) + (A / B * v n - u n) ≤ _
    apply le_of_eq
    have hl : log (u n) - log (v n) = a^2 / 2 + a * (exp t * (x + n)) := by
      unfold u v a
      rw [log_line, log_line]
      ring
    rw [hl]
    unfold r
    ring
  have he := Summable.tsum_le_tsum h (hu.mul_right _)
    (((hu.mul_left _).sub (hr.mul_left _)).add ((hv.mul_left _).sub hu))
  rw [tsum_mul_right, Summable.tsum_add ((hu.mul_left _).sub (hr.mul_left _))
    ((hv.mul_left _).sub hu), Summable.tsum_sub (hu.mul_left _) (hr.mul_left _),
    Summable.tsum_sub (hv.mul_left _) hu, tsum_mul_left, tsum_mul_left, tsum_mul_left] at he
  change A * (log A - log B) ≤ (a^2 / 2 * A - a * k₁ t x) + (A / B * B - A) at he
  rw [div_mul_cancel₀ _ (k_pos t (x + y)).ne', sub_self, add_zero] at he
  exact he

private theorem shift_continuous (t y : ℝ) : Continuous (fun x => k t (x - y)) :=
  (k_continuous t).comp (continuous_id.sub continuous_const)

/-- The divergence from a single translate to the noise law is bounded
by the corresponding divergence on the real line. -/
theorem translated_cost (t y : ℝ) :
    -noiseH t - (∫ x in (0 : ℝ)..1, k t (x - y) * log (k t x)) ≤
      (exp t * y)^2 / 2 := by
  have hk := shift_continuous t y
  have hl := hk.log (fun x => (k_pos t (x - y)).ne')
  have hl0 := (k_continuous t).log (fun x => (k_pos t x).ne')
  have hr : Continuous (fun x => k₁ t (x - y)) :=
    (k₁_continuous t).comp (continuous_id.sub continuous_const)
  have h1 : Continuous (fun x => k t (x - y) * log (k t (x - y))) := hk.mul hl
  have h2 : Continuous (fun x => k t (x - y) * log (k t x)) := hk.mul hl0
  have h3 : Continuous (fun x => (exp t * y)^2 / 2 * k t (x - y)) := continuous_const.mul hk
  have h4 : Continuous (fun x => exp t * y * k₁ t (x - y)) := continuous_const.mul hr
  have he : (∫ x in (0 : ℝ)..1,
        k t (x - y) * log (k t (x - y)) - k t (x - y) * log (k t x)) ≤
      ∫ x in (0 : ℝ)..1, (exp t * y)^2 / 2 * k t (x - y) - exp t * y * k₁ t (x - y) := by
    refine intervalIntegral.integral_mono zero_le_one
      ((h1.sub h2).intervalIntegrable _ _) ((h3.sub h4).intervalIntegrable _ _) ?_
    intro x
    simpa only [sub_add_cancel, mul_sub] using kernel_log_shift t (x - y) y
  rw [intervalIntegral.integral_sub (h1.intervalIntegrable _ _) (h2.intervalIntegrable _ _),
    intervalIntegral.integral_sub (h3.intervalIntegrable _ _) (h4.intervalIntegrable _ _),
    shift_log_noise, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_k, integral_k₁, mul_one, mul_zero, sub_zero] at he
  exact he

private theorem gibbs {f q : ℝ → ℝ} (cf : Continuous f) (cq : Continuous q)
    (pf : ∀ x, 0 < f x) (pq : ∀ x, 0 < q x)
    (uf : (∫ x in (0 : ℝ)..1, f x) = 1) (uq : (∫ x in (0 : ℝ)..1, q x) = 1) :
    (∫ x in (0 : ℝ)..1, f x * log (q x)) ≤ ∫ x in (0 : ℝ)..1, f x * log (f x) := by
  have hq : Continuous (fun x => f x * log (q x)) := cf.mul (cq.log fun x => (pq x).ne')
  have hf : Continuous (fun x => f x * log (f x)) := cf.mul (cf.log fun x => (pf x).ne')
  have he : (∫ x in (0 : ℝ)..1, f x * log (q x) - f x * log (f x)) ≤
      ∫ x in (0 : ℝ)..1, q x - f x := by
    refine intervalIntegral.integral_mono zero_le_one
      ((hq.sub hf).intervalIntegrable _ _) ((cq.sub cf).intervalIntegrable _ _) ?_
    intro x
    have h := tangent (pf x) (pf x) (pq x) (pf x)
    simpa only [div_mul_cancel₀ _ (pf x).ne', sub_self, mul_zero, zero_add, mul_sub] using h
  rw [intervalIntegral.integral_sub (hq.intervalIntegrable _ _) (hf.intervalIntegrable _ _),
    intervalIntegral.integral_sub (cq.intervalIntegrable _ _) (cf.intervalIntegrable _ _),
    uq, uf, sub_self] at he
  exact sub_nonpos.mp he

variable {Ω : Type*} [Fintype Ω]
variable (w Y : Ω → ℝ)

private theorem mix_test {F : ℝ → ℝ} (hc : Continuous F) (hp : Function.Periodic F 1)
    (t : ℝ) :
    (∫ x in (0 : ℝ)..1, p w Y t x * F x) =
      ∑ i, w i * ∫ x in (0 : ℝ)..1, k t (x - Y i) * F x := by
  simpa only [test_k hc hp] using (test_p w Y hc hp t).symm

variable (hw : ∀ i, 0 < w i) (hs : ∑ i, w i = 1)
include hw hs

theorem h_sub_noiseH_nonneg (t : ℝ) : 0 ≤ h w Y t - noiseH t := by
  have hc := (p_continuous w Y t).log (fun x => (p_pos w Y hw hs t x).ne')
  have he := mix_test w Y hc ((p_periodic w Y t).comp log) t
  have hi (i : Ω) :
      (∫ x in (0 : ℝ)..1, k t (x - Y i) * log (p w Y t x)) ≤ -noiseH t := by
    rw [← shift_log_noise t (Y i)]
    exact gibbs (shift_continuous t (Y i)) (p_continuous w Y t) (fun x => k_pos t _)
      (p_pos w Y hw hs t) (integral_k t (Y i)) (integral_p w Y hs t)
  have hu := sum_le_sum (s := univ) (fun i _ => mul_le_mul_of_nonneg_left (hi i) (hw i).le)
  rw [← sum_mul, hs, one_mul, ← he] at hu
  unfold h
  linarith only [hu]

/-- The weighted squared displacement controls the output entropy gain. -/
theorem h_sub_noiseH_le_moment (t : ℝ) :
    h w Y t - noiseH t ≤ ∑ i, w i * ((exp t * Y i)^2 / 2) := by
  have h0 : (∫ x in (0 : ℝ)..1, k t x) = 1 := by simpa using integral_k t 0
  have hc := (k_continuous t).log (fun x => (k_pos t x).ne')
  have he := mix_test w Y hc ((k_periodic t).comp log) t
  have hg := gibbs (p_continuous w Y t) (k_continuous t) (p_pos w Y hw hs t)
    (k_pos t) (integral_p w Y hs t) h0
  have hu := sum_le_sum (s := univ)
    (fun i _ => mul_le_mul_of_nonneg_left (translated_cost t (Y i)) (hw i).le)
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, hs, one_mul] at hu
  rw [← he] at hu
  unfold h
  linarith only [hu, hg]

theorem h_sub_noiseH_le_half (L : ℝ) (hy : ∀ i, |Y i| ≤ exp (-L)) :
    h w Y L - noiseH L ≤ 1 / 2 := by
  refine (h_sub_noiseH_le_moment w Y hw hs L).trans ?_
  calc
    _ ≤ ∑ i, w i * (1 / 2) := by
      refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hw i).le
      have h := mul_le_mul_of_nonneg_left (hy i) (exp_pos L).le
      rw [← exp_add, add_neg_cancel, exp_zero] at h
      have he : |exp L * Y i| ≤ 1 := by rw [abs_mul, abs_of_pos (exp_pos L)]; exact h
      apply div_le_div_of_nonneg_right _ (by norm_num)
      simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) he 2
    _ = _ := by rw [← sum_mul, hs, one_mul]

theorem h_sub_noiseH_le_one (L : ℝ) (hy : ∀ i, |Y i| ≤ exp (-L)) :
    h w Y L - noiseH L ≤ 1 :=
  (h_sub_noiseH_le_half w Y hw hs L hy).trans (by norm_num)

end EntropySubgroups.Heat
