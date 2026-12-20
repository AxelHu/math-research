import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A quadratic expansion estimate on the unit circle. -/

noncomputable section
namespace SpectralThresholds

private def remainder (z w : ℂ) (n : ℕ) : ℂ :=
  w * (z^n - w^n) - n * w^n * (z - w)

private lemma remainder_succ (z w : ℂ) (n : ℕ) :
    remainder z w (n+1) = z * remainder z w n + n * w^n * (z-w)^2 := by
  unfold remainder
  rw [Nat.cast_succ, pow_succ, pow_succ]
  ring

private lemma remainder_bound {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (n : ℕ) :
    ‖remainder z w n‖ ≤ n * ((n : ℝ)-1) / 2 * ‖z-w‖^2 := by
  induction n with
  | zero => simp [remainder]
  | succ n ih =>
    rw [remainder_succ]
    apply (norm_add_le _ _).trans
    rw [norm_mul, hz, one_mul, norm_mul, norm_mul, norm_pow, hw, one_pow,
      mul_one, Complex.norm_natCast, norm_pow, Nat.cast_succ]
    linarith only [ih]

/-- On the unit circle one step of the multiplier recovers the linear
part of a chord up to a quadratic remainder. -/
theorem chord_step {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (b : ℕ) :
    b * ‖z-w‖ ≤ ‖z^b-w^b‖ + b * ((b : ℝ)-1) / 2 * ‖z-w‖^2 := by
  have eq : b * w^b * (z-w) = w * (z^b-w^b) - remainder z w b := by
    unfold remainder
    ring
  have h := norm_sub_le (w * (z^b-w^b)) (remainder z w b)
  rw [← eq, norm_mul, norm_mul, Complex.norm_natCast, norm_pow, hw, one_pow,
    mul_one, norm_mul, hw, one_mul] at h
  exact h.trans (add_le_add le_rfl (remainder_bound hz hw b))

end SpectralThresholds
