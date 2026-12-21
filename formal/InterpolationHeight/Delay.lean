import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Removing extra whole periods from the delay search

Here r = μ². Both bounds are stated after multiplying by (r-1)r^n,
so there are no divisions at the endpoints.
-/

namespace InterpolationHeight.Delay
open Real

private theorem sine_bound (n : ℕ) (x : ℝ) :
    |sin (n * x)| ≤ n * |sin x| := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, sin_add]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul, add_mul, one_mul]
    apply add_le_add
    · exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans ih
    · exact mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _)

private theorem power_bound (n : ℕ) (r : ℝ) (h : 4 ≤ r) :
    (n : ℝ) ^ 2 * (r - 1) ≤ r ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    by_cases eq : n = 0
    · simp [eq]
    have hn : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr eq
    have hsq : ((n:ℝ) + 1) ^ 2 ≤ r * n ^ 2 := by
      calc
        _ ≤ (2 * (n:ℝ)) ^ 2 := by gcongr; linarith
        _ ≤ r * n ^ 2 := by nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg (n:ℝ))]
    rw [Nat.cast_succ, pow_succ r]
    apply (mul_le_mul_of_nonneg_right hsq (show 0 ≤ r - 1 by linarith)).trans
    linarith [mul_le_mul_of_nonneg_left ih (show 0 ≤ r by linarith)]

theorem flat (k n : ℕ) (r θ : ℝ) (hr : 4 ≤ r) :
    (r - 1) * |cos ((k + 2 * (n:ℝ)) * θ) - cos (k * θ)| ≤
      2 * (r ^ n - 1) := by
  by_cases h : n = 0
  · simp [h]
  have hpow := le_self_pow₀ (show 1 ≤ r by linarith) h
  have hcos : |cos ((k + 2 * (n:ℝ)) * θ) - cos (k * θ)| ≤ 2 :=
    (abs_sub _ _).trans ((add_le_add (abs_cos_le_one _) (abs_cos_le_one _)).trans (by norm_num))
  nlinarith

theorem curved (k n : ℕ) (r θ : ℝ) (hr : 4 ≤ r) :
    (r - 1) * |cos ((k + 2 * (n:ℝ)) * θ) - cos (k * θ)| ≤
      2 * (r ^ n - 1) * (k + 1) * (1 - cos θ ^ 2) := by
  by_cases h : n = 0
  · simp [h]
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
  have h1 : ((k:ℝ) + n) * n ≤ (k + 1) * (n:ℝ) ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left (show (n:ℝ) ≤ (n:ℝ)^2 by nlinarith)
      (Nat.cast_nonneg (α := ℝ) k)]
  rw [cos_sub_cos, show ((k + 2 * (n:ℝ)) * θ + k * θ) / 2 = ((k+n:ℕ) : ℝ) * θ by
      push_cast; ring, show ((k + 2 * (n:ℝ)) * θ - k * θ) / 2 = n * θ by ring,
      abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0:ℝ) < 2),
      show 1 - cos θ ^ 2 = |sin θ|^2 by rw [sq_abs]; linarith [sin_sq_add_cos_sq θ]]
  have hr1 : 0 ≤ r - 1 := by linarith
  calc
    _ ≤ (r - 1) * (2 * (((k+n:ℕ):ℝ) * |sin θ|) * (n * |sin θ|)) := by
      gcongr
      · exact sine_bound _ _
      · exact sine_bound _ _
    _ = 2 * ((r - 1) * (((k:ℝ) + n) * n)) * |sin θ|^2 := by push_cast; ring
    _ ≤ 2 * ((r - 1) * ((k+1) * (n:ℝ)^2)) * |sin θ|^2 := by gcongr
    _ = 2 * ((n:ℝ)^2 * (r-1)) * (k+1) * |sin θ|^2 := by ring
    _ ≤ _ := by gcongr; exact power_bound _ _ hr

end InterpolationHeight.Delay
