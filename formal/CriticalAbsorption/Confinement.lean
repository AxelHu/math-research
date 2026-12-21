import CriticalAbsorption.Corridor

/-!
# A finite-variance lower bound for every time horizon

The start is in angle coordinates. Starting at the midpoint costs
at most two extra units in the negative logarithm for every horizon.
-/

namespace CriticalAbsorption.Centered

open MeasureTheory Set Real Filter

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  (D : Centered μ) [IsProbabilityMeasure μ]

private theorem wave_le {t : ℝ} (ht : |t| ≤ 1/4) {y : ℝ}
    (hy : y ∈ Icc (0 : ℝ) π) : wave t y ≤ exp 1 := by
  have ha := mul_le_mul_of_nonneg_right (abs_le.mp ht).2 hy.1
  exact (mul_le_of_le_one_right (exp_pos _).le (sin_le_one _)).trans
    (exp_le_exp.mpr (by linarith [hy.2, pi_lt_four]))

theorem iterate_test {k t rate : ℝ} {G : Mark μ}
    (ht : |t| ≤ 1/4) (hr : 0 < rate)
    (h : ∀ y ∈ Icc (0 : ℝ) π, rate * wave t y ≤
      ∫ ω, G.value ω * survivingWave t (y + k*D.X ω) ∂μ)
    (n : ℕ) (y : ℝ) :
    rate^n * survivingWave t y ≤ exp 1 * D.corridor k G n y := by
  induction n generalizing y with
  | zero =>
    by_cases hy : y ∈ Icc (0 : ℝ) π
    · simpa [survivingWave, corridor, pathWeight, hy] using wave_le ht hy
    · simp [survivingWave, corridor, pathWeight, hy]
  | succ n ih =>
    by_cases hy : y ∈ Icc (0 : ℝ) π
    · have hstep := D.corridor_step k G n hy
      rw [survivingWave, if_pos hy, pow_succ, mul_assoc]
      apply le_trans (mul_le_mul_of_nonneg_left (h y hy) (pow_nonneg hr.le n))
      rw [hstep.2, ← integral_const_mul, ← integral_const_mul]
      apply integral_mono_of_nonneg _ (hstep.1.const_mul (exp 1))
      · refine Eventually.of_forall fun z ↦ ?_
        have hlocal := mul_le_mul_of_nonneg_left (ih (y + k*D.X z)) (G.allowed z).1
        simpa only [mul_left_comm (G.value z)] using hlocal
      · exact Eventually.of_forall fun z ↦ mul_nonneg (pow_nonneg hr.le n)
          (mul_nonneg (G.allowed z).1 (surviving_nonneg _ _))
    · rw [survivingWave, if_neg hy, mul_zero]
      exact mul_nonneg (exp_pos _).le (D.corridor_nonneg k G _ _)

/-- The bound is uniform over all times and all marks with the stated
budget. No third moment of the original step is required. -/
theorem midpoint (D : Centered μ) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ (k : ℝ), 0 < k → k ≤ δ →
      ∀ G : Mark μ, G.cost ≤ k^2 * D.variance / 1000000 →
      ∀ n : ℕ, exp (-2 + n * (-(k^2 * D.variance) / 2 + k^2 * D.fourth k / 256 -
        641 * G.cost - C*k^4)) ≤ D.corridor k G n (π/2) := by
  obtain ⟨δ,C,hδ,hC,hs⟩ := D.spectral
  refine ⟨δ,C,hδ,hC,?_⟩
  intro k hk hk' G hg n
  obtain ⟨t,rate,ht,_,_,hr,hl,hi⟩ := hs k hk hk' G hg
  have hbound := D.iterate_test ht hr hi n (π/2)
  have hy : π / 2 ∈ Icc (0 : ℝ) π := ⟨by positivity, by linarith [pi_pos]⟩
  rw [survivingWave, if_pos hy, wave, sin_pi_div_two, mul_one,
    ← exp_log (pow_pos hr n), log_pow, ← exp_add] at hbound
  apply le_of_mul_le_mul_left _ (exp_pos 1)
  apply le_trans _ hbound
  rw [← exp_add, exp_le_exp]
  linarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg n),
    mul_le_mul_of_nonneg_right (abs_le.mp ht).1 hy.1, pi_lt_four]

private theorem middle_sine {y : ℝ} (hy : y ∈ Icc (π/4) (3*π/4)) : 1/2 ≤ sin y := by
  have half (u : ℝ) (hu : π/4 ≤ u) (hu' : u ≤ π/2) : 1/2 ≤ sin u := by
    have hp : 0 ≤ u := by linarith [pi_pos]
    have hs := sin_nonneg_of_nonneg_of_le_pi hp (show u ≤ π by linarith [pi_pos])
    have h := mul_abs_le_abs_sin (show |u| ≤ π/2 by rwa [abs_of_nonneg hp])
    rw [abs_of_nonneg hp, abs_of_nonneg hs] at h
    apply le_trans _ h
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ pi_pos).mpr (by linarith)
  rcases le_total y (π/2) with h | h
  · exact half y hy.1 h
  · rw [← sin_pi_sub]
    exact half (π-y) (by linarith [hy.2]) (by linarith)

/-- The middle half used before the final steering segment of a block. -/
theorem middle_half (D : Centered μ) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ (k : ℝ), 0 < k → k ≤ δ →
      ∀ G : Mark μ, G.cost ≤ k^2 * D.variance / 1000000 →
      ∀ (n : ℕ) (y : ℝ), y ∈ Icc (π/4) (3*π/4) →
        exp (-2 + n * (-(k^2 * D.variance) / 2 + k^2 * D.fourth k / 256 -
          641 * G.cost - C*k^4)) / 2 ≤ D.corridor k G n y := by
  obtain ⟨δ,C,hδ,hC,hs⟩ := D.spectral
  refine ⟨δ,C,hδ,hC,?_⟩
  intro k hk hk' G hg n y hy
  obtain ⟨t,rate,ht,_,_,hr,hl,hi⟩ := hs k hk hk' G hg
  have hbound := D.iterate_test ht hr hi n y
  have hy' : y ∈ Icc (0 : ℝ) π := ⟨by linarith [pi_pos,hy.1], by linarith [pi_pos,hy.2]⟩
  rw [survivingWave, if_pos hy', wave, ← mul_assoc, ← exp_log (pow_pos hr n),
    log_pow, ← exp_add] at hbound
  apply le_of_mul_le_mul_left _ (exp_pos 1)
  apply le_trans _ hbound
  rw [← mul_div_assoc, ← exp_add, div_eq_mul_one_div]
  apply mul_le_mul _ (middle_sine hy) (by norm_num) (exp_pos _).le
  rw [exp_le_exp]
  linarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg n),
    mul_le_mul_of_nonneg_right (abs_le.mp ht).1 hy'.1, pi_lt_four, hy'.2]

end

end CriticalAbsorption.Centered
