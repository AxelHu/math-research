import SpectralThresholds.Orbit

/-! Discounted squared error over a common period, scaled to clear denominators. -/

noncomputable section
namespace SpectralThresholds
open Function

variable {A I : Type*} {b : ℕ} (T : A → A) (τ : I → I) (e : A → ℂ) (g : I → ℂ)

/-- This is the finite discounted loss over the next n steps times b^n. -/
def blockLoss (b : ℕ) : ℕ → A → I → ℝ
  | 0, _, _ => 0
  | n+1, x, t => (b : ℝ)^(n+1) * ‖e x - g t‖^2 + blockLoss b n (T x) (τ t)

lemma blockLoss_append (n : ℕ) (x : A) (t : I) :
    blockLoss T τ e g b (n+1) x t = b * blockLoss T τ e g b n x t +
      b * ‖e (T^[n] x) - g (τ^[n] t)‖^2 := by
  induction n generalizing x t with
  | zero => simp [blockLoss]
  | succ n ih =>
    rw [blockLoss, ih, blockLoss, iterate_succ_apply,
      iterate_succ_apply, pow_succ _ (n+1)]
    ring

/-- With period P the loss satisfies a first-order recursion without a remainder. -/
theorem blockLoss_cycle {P : ℕ} (hT : ∀ x, T^[P] x = x) (hτ : ∀ t, τ^[P] t = t)
    (x : A) (t : I) :
    b * blockLoss T τ e g b P x t =
      b * ((b : ℝ)^P-1) * ‖e x-g t‖^2 + blockLoss T τ e g b P (T x) (τ t) := by
  have h := blockLoss_append (b := b) T τ e g P x t
  rw [blockLoss, hT, hτ, pow_succ] at h
  linarith only [h]

lemma chord_cost (x y z : ℂ) :
    ‖x-y‖^2 ≤ 2 * (‖x-z‖^2 + ‖y-z‖^2) := by
  have h := norm_sub_le (x-z) (y-z)
  rw [sub_sub_sub_cancel_right] at h
  nlinarith only [sq_nonneg (‖x-z‖-‖y-z‖), pow_le_pow_left₀ (norm_nonneg _) h 2]

end SpectralThresholds
