import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace SmoothDissonance.Windows

/-- Each large index has a strictly earlier admissible predecessor.  The
predecessor need not be above the cutoff.  All differences here are signed. -/
theorem telescope (I : ℕ → ℝ) (n₀ : ℕ) (t : ℝ)
    (hI : ∀ n, 0 ≤ I n) (ht : 0 ≤ t)
    (hstep : ∀ n, n₀ ≤ n → ∃ j < n, t * ((n : ℝ) - j) ≤ I n - I j) :
    ∀ n : ℕ, t * ((n : ℝ) - n₀) ≤ I n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n₀ ≤ n
    · obtain ⟨j, hj, hgain⟩ := hstep n hn
      calc
        t * ((n : ℝ) - n₀) = t * ((n : ℝ) - j) + t * ((j : ℝ) - n₀) := by ring
        _ ≤ (I n - I j) + I j := add_le_add hgain (ih j hj)
        _ = I n := sub_add_cancel _ _
    · have hle : (n : ℝ) ≤ n₀ := by exact_mod_cast (Nat.le_of_not_ge hn)
      exact (mul_nonpos_of_nonneg_of_nonpos ht (sub_nonpos.mpr hle)).trans (hI n)

/-- Exact endpoint subtraction before estimating or rounding a window length. -/
theorem endpoint_sub (I : ℕ → ℝ) (n N : ℕ) (a b : ℝ) (hN : N ≤ n)
    (hlo : a * n ≤ I n) (hhi : I (n - N) ≤ b * (↑(n - N) : ℝ)) :
    a * n - b * ((n : ℝ) - N) ≤ I n - I (n - N) := by
  rw [Nat.cast_sub hN] at hhi
  exact sub_le_sub hlo hhi

/-- A real (unrounded) window has no additive loss. -/
theorem real_window (n θ a b X Y : ℝ) (hlo : a * n ≤ X)
    (hhi : Y ≤ b * ((1 - θ) * n)) :
    (a - (1 - θ) * b) * n ≤ X - Y := by
  calc
    (a - (1 - θ) * b) * n = a * n - b * ((1 - θ) * n) := by ring
    _ ≤ X - Y := sub_le_sub hlo hhi

/-- Rounding a window down loses at most one unit of the upper slope. -/
theorem floor_window (I : ℕ → ℝ) (n : ℕ) (θ a b : ℝ)
    (hθ : 0 < θ) (hθ₁ : θ ≤ 1) (ha : 0 ≤ a) (hab : a ≤ b)
    (hlo : a * n ≤ I n)
    (hhi : I (n - ⌊θ * n⌋₊) ≤ b * (↑(n - ⌊θ * n⌋₊) : ℝ)) :
    (a - (1 - θ) * b) * n - b ≤ I n - I (n - ⌊θ * n⌋₊) := by
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  have hupper : θ * n ≤ n := by simpa using mul_le_mul_of_nonneg_right hθ₁ hn
  have hN : ⌊θ * n⌋₊ ≤ n := by
    exact_mod_cast (Nat.floor_le (mul_nonneg hθ.le hn)).trans hupper
  have hleft : (n : ℝ) - ⌊θ * n⌋₊ ≤ (1 - θ) * n + 1 := by
    nlinarith only [Nat.lt_floor_add_one (θ * (n : ℝ))]
  have herr := mul_le_mul_of_nonneg_left hleft (ha.trans hab)
  calc
    (a - (1 - θ) * b) * n - b = a * n - b * ((1 - θ) * n + 1) := by ring
    _ ≤ a * n - b * ((n : ℝ) - ⌊θ * n⌋₊) := sub_le_sub_left herr _
    _ ≤ I n - I (n - ⌊θ * n⌋₊) := endpoint_sub I n _ a b hN hlo hhi

end SmoothDissonance.Windows
