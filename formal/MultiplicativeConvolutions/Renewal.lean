import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
The equilibrium computation on a renewal clock. The finite-depth formula
is exact for a real clock, without any common denominator on the lengths.
-/

open Finset
noncomputable section
namespace MultiplicativeConvolutions

variable {ι : Type*} [Fintype ι]

def survive (p d : ι → ℝ) (t : ℝ) : ℝ :=
  ∑ i, if t < d i then p i else 0

/-- Sum over reversed prefixes of at most n completed letters, including
the probability of the next letter crossing the remaining time. -/
def reversed (p d : ι → ℝ) : ℕ → ℝ → ℝ
  | 0, t => survive p d t
  | n+1, t => survive p d t +
      ∑ i, if d i ≤ t then p i * reversed p d n (t - d i) else 0

theorem reversed_eq_one (p d : ι → ℝ) (hp : ∑ i, p i = 1)
    {a : ℝ} (hd : ∀ i, a ≤ d i) (n : ℕ) (t : ℝ)
    (ht : t < (n+1 : ℝ) * a) :
    reversed p d n t = 1 := by
  induction n generalizing t with
  | zero =>
    have he : t < a := by simpa using ht
    simpa only [reversed, survive, if_pos (he.trans_le (hd _))] using hp
  | succ n ih =>
    rw [reversed, survive, ← sum_add_distrib, ← hp]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : d i ≤ t
    · have hc : t - d i < (n+1 : ℝ) * a := by
        push_cast at ht
        nlinarith [hd i]
      rw [if_neg (not_lt.mpr hi), if_pos hi, ih _ hc, zero_add, mul_one]
    · rw [if_pos (lt_of_not_ge hi), if_neg hi, add_zero]

/-- Incoming mass at final delay u after time t. The last consumed letter,
if any, must have duration strictly greater than u. -/
def incoming (p d : ι → ℝ) (n : ℕ) (u t : ℝ) : ℝ :=
  survive p d (u+t) +
    ∑ i, if u < d i ∧ d i ≤ u+t then p i * reversed p d n (u+t - d i) else 0

theorem renewal_balance (p d : ι → ℝ) (hp : ∑ i, p i = 1)
    {a : ℝ} (hd : ∀ i, a ≤ d i) (n : ℕ) (u t : ℝ)
    (ht : 0 ≤ t) (hn : t < (n+1 : ℝ) * a) :
    incoming p d n u t = survive p d u := by
  rw [incoming, survive, survive, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : u+t < d i
  · have hu : u < d i := by linarith
    simp [hu, h, not_le.mpr h]
  · by_cases h' : u < d i
    · have hc : u+t - d i < (n+1 : ℝ) * a := by linarith
      simp [h, h', le_of_not_gt h, reversed_eq_one p d hp hd n _ hc]
    · simp [h, h']

/-- A finite block carries additive information with a bounded endpoint
loss. Choosing the number of subdivisions high enough removes that loss. -/
theorem exact_rate {a b L : ℝ} (h : ∀ n : ℕ, |n*a - n*b| ≤ L) : a = b := by
  by_contra hab
  have hpos := abs_pos.mpr (sub_ne_zero.mpr hab)
  obtain ⟨n, hn⟩ := exists_nat_gt (L / |a-b|)
  have he := h n
  rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg n)] at he
  exact (not_lt.mpr he) ((div_lt_iff₀ hpos).mp hn)

end MultiplicativeConvolutions
