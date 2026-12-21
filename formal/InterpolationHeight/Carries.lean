import Mathlib.Data.Int.GCD
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Homogeneous base conversion at a prescribed length, with signed digits. -/

namespace InterpolationHeight.Carries
open Finset

variable {A B : ℤ}

private theorem first_digit (hA : 0 < A) (hB : 0 < B) (cop : IsCoprime A B)
    (n : ℤ) (hn : 0 ≤ n) (m : ℕ) :
    ∃ r q : ℤ, 0 ≤ r ∧ r < A ∧ 0 ≤ q ∧ A * q = n + r * B ^ m := by
  obtain ⟨x, y, h⟩ := (show IsCoprime A (B ^ m) from cop.pow_right)
  let r := (-y * n) % A
  let q := x * n - ((-y * n) / A) * B ^ m
  have hr : 0 ≤ r := Int.emod_nonneg _ hA.ne'
  have hq : A * q = n + r * B ^ m := by
    have he := Int.emod_add_mul_ediv (-y * n) A
    dsimp [r, q]
    linear_combination n * h - B ^ m * he
  refine ⟨r, q, hr, Int.emod_lt_of_pos _ hA, ?_, hq⟩
  apply nonneg_of_mul_nonneg_right _ hA
  rw [hq]
  positivity

/-- The last digit has an exact geometric-series estimate even before
the hypothesis n ≤ A^m is imposed. -/
theorem carries (hB : 0 < B) (hAB : B < A) (cop : IsCoprime A B)
    (m : ℕ) (n : ℤ) (hn : 0 ≤ n) :
    ∃ d : ℕ → ℤ,
      (∀ i < m, -A < d i ∧ d i ≤ 0) ∧ 0 ≤ d m ∧
      (A - B) * (d m * A ^ m - n) ≤ (A - 1) * B * (A ^ m - B ^ m) ∧
      (∑ i ∈ range (m + 1), d i * A ^ i * B ^ (m - i)) = n := by
  have hA := hB.trans hAB
  induction m generalizing n with
  | zero => exact ⟨fun _ => n, by simp, hn, by simp, by simp⟩
  | succ m ih =>
    obtain ⟨r, q, hr, hrA, hq, eq⟩ := first_digit hA hB cop n hn (m + 1)
    obtain ⟨d, hd, last, bound, total⟩ := ih q hq
    let e : ℕ → ℤ := fun i => Nat.casesOn i (-r) d
    refine ⟨e, ?_, last, ?_, ?_⟩
    · rintro (_|i) hi
      · change -A < -r ∧ -r ≤ 0
        omega
      · exact hd i (by omega)
    · change (A - B) * (d m * A ^ (m + 1) - n) ≤ _
      have step := mul_le_mul_of_nonneg_left bound hA.le
      have gain := mul_le_mul_of_nonneg_right (show r ≤ A - 1 by omega)
        (show 0 ≤ (A - B) * B ^ (m + 1) by
          exact mul_nonneg (sub_nonneg.mpr hAB.le) (by positivity))
      rw [pow_succ] at eq gain
      rw [pow_succ, pow_succ]
      linear_combination step + gain + (A - B) * eq
    · rw [sum_range_succ']
      have shift :
          (∑ i ∈ range (m + 1), e (i+1) * A ^ (i+1) * B ^ (m+1 - (i+1))) =
            A * (∑ i ∈ range (m+1), d i * A ^ i * B ^ (m-i)) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro i _
        change d i * _ * _ = _
        rw [Nat.add_sub_add_right, pow_succ]
        ring
      rw [shift, total, eq]
      simp [e]

theorem bounded_digits (hB : 0 < B) (hAB : B < A) (cop : IsCoprime A B)
    (m : ℕ) (n : ℤ) (hn : 0 ≤ n) (size : n ≤ A ^ m) :
    ∃ d : ℕ → ℤ, (∀ i ≤ m, |d i| ≤ 1 + (A - 1) * B) ∧
      (∑ i ∈ range (m + 1), d i * A ^ i * B ^ (m - i)) = n := by
  obtain ⟨d, hd, last, bound, total⟩ := carries hB hAB cop m n hn
  refine ⟨d, ?_, total⟩
  intro i hi
  have hA := hB.trans hAB
  obtain eq | lt := hi.eq_or_lt
  · subst i
    rw [abs_of_nonneg last]
    apply (mul_le_mul_iff_left₀ (pow_pos hA m)).mp
    have haux : d m * A ^ m - n ≤ (A - 1) * B * A ^ m := by
      by_cases h : d m * A ^ m - n ≤ 0
      · exact h.trans (mul_nonneg (mul_nonneg (by omega) hB.le) (by positivity))
      have hle := mul_le_mul_of_nonneg_right (show 1 ≤ A - B by omega) (le_of_not_ge h)
      have hsub := mul_le_mul_of_nonneg_left (sub_le_self (A ^ m) (pow_nonneg hB.le m))
        (mul_nonneg (show 0 ≤ A - 1 by omega) hB.le)
      linarith
    linarith
  · obtain ⟨lower, upper⟩ := hd i lt
    rw [abs_of_nonpos upper]
    nlinarith

theorem square_packing (u v r : ℤ) :
    4 * (u * v + r) =
      (u + v)^2 - (u - v)^2 + (r + 1)^2 - (r - 1)^2 := by ring

end InterpolationHeight.Carries
