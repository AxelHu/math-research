import TrigonometricGaps.Band
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
Shared parameters for the final block of a spectrum. Lengths in the
definition of M count turns. The spectral calculation uses radians.
-/

noncomputable section
open Real Set
open TrigonometricGaps.Exchange

namespace TrigonometricGaps.Grid

def len (N k : ℕ) : ℕ := N + k + 1

def radius (N k : ℕ) : ℝ := ((N - k : ℕ) : ℝ) * π / len N k

def angle (N k j : ℕ) : ℝ := (2 * (j : ℝ) + 1) * π / len N k

def node (N k l : ℕ) : ℝ := -radius N k + 2 * π * l / len N k

def sign (N k : ℕ) : ℝ := (-1 : ℝ) ^ len N k

def denom (N k : ℕ) (x : ℝ) : ℝ :=
  ∏ j ∈ Finset.range (k + 1), (cos x + cos (angle N k j))

def terminal (N k : ℕ) : Set ℝ :=
  {r | ∃ n : ℕ, k < n ∧ n ≤ N ∧ (n : ℝ) = r}

def atNode (N k : ℕ) (x : ℝ) : Prop := ∃ l : ℕ, l ≤ N - k ∧ x = node N k l

def Valid (N k : ℕ) (w : Fin (N - k + 1) → ℝ) : Prop :=
  (∀ l, 0 ≤ w l) ∧ (∑ l, w l) = 1 ∧ ∀ n : ℕ, k < n → n ≤ N →
    (∑ l, (w l : ℂ) * wave n (node N k l.val)) = 0

theorem len_pos (N k : ℕ) : 0 < len N k := by unfold len; omega

theorem radius_pos {N k : ℕ} (h : k < N) : 0 < radius N k := by
  have h₁ : 0 < N - k := by omega
  have h₂ := len_pos N k
  unfold radius
  positivity

theorem node_zero (N k : ℕ) : node N k 0 = -radius N k := by simp [node]

end TrigonometricGaps.Grid
