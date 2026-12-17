import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The integer gain, the two separate rank obstructions, and the
cost assigned to a star with independent rows. -/
namespace ConditionalPowers

/-- Rank u on a fixed v-space costs exactly this many parameters.
Dimensions are recorded by natural numbers; subtraction takes place in ℤ. -/
theorem grassmann_count (m k v u : ℤ) :
    k*(m-k) - ((k-u)*(m-v-(k-u)) + u*(m-k)) = (k-u)*(v-u) := by ring

/-- Rounding is available because the label cost h is the very same
number in both inequalities. -/
theorem rounded_loss {u v k : ℕ} {h t : ℝ}
    (ht : t ≤ v + h) (hbad : u + h ≤ k) :
    ⌈t⌉₊ ≤ k + (v-u) := by
  apply Nat.ceil_le.mpr
  have h1 : (v:ℝ) ≤ u + ((v-u:ℕ):ℝ) := by
    exact_mod_cast (show v ≤ u + (v-u) by omega)
  push_cast
  linarith

theorem codimension_loss {u v k : ℕ} {h t : ℝ}
    (ht : t ≤ v + h) (hbad : u + h ≤ k) (hu : u < k) :
    ⌈t⌉₊ ≤ k + (k-u)*(v-u) := by
  refine (rounded_loss ht hbad).trans (Nat.add_le_add_left ?_ _)
  simpa only [one_mul] using
    (Nat.mul_le_mul_right (v-u) (show 1 ≤ k-u by omega))

theorem strict_star {s r : ℕ} {h t : ℝ}
    (ht : t ≤ r + h) (hs : (s:ℝ) < t) (hh : 0 < h) :
    (s:ℝ) < ((min s r : ℕ):ℝ) + h := by
  rcases le_total s r with hsr | hrs
  · rw [min_eq_left hsr]
    linarith
  · rw [min_eq_right hrs]
    exact hs.trans_le ht

theorem full_star {s r : ℕ} {t : ℝ}
    (ht : t ≤ r) (hs : (s:ℝ) < t) : min s r = s ∧ s+1 ≤ r := by
  have h : s < r := by exact_mod_cast hs.trans_le ht
  exact ⟨min_eq_left h.le, h⟩

theorem sharp_codimension {v k : ℕ} (hk : k ≥ 1) (hv : k ≤ v) :
    (k - (k-1)) * (v - (k-1)) = (v+1)-k := by
  rw [show k - (k-1) = 1 by omega, one_mul]
  omega

end ConditionalPowers
