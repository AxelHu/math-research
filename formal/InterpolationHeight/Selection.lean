import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.NumberTheory.Padics.PadicNorm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Simultaneous norm selection

The same bounded dictionary realizes all finite-place maxima and at least
the real absolute row sum. It is used both before and after a circuit.
-/

namespace InterpolationHeight
open Finset

variable {I : Type*}

private theorem magnitude (P : Finset ℕ) (prime : ∀ p ∈ P, p.Prime)
    (pick : ℕ → I) (i : I) :
    ∃ u : ℕ, 1 ≤ u ∧ u ≤ ∏ p ∈ P, p ∧ (∀ p ∈ P, p ∣ u ↔ i ≠ pick p) := by
  classical
  let a : ℕ → ℕ := fun p => if i = pick p then 1 else 0
  have nz : ∀ p ∈ P, id p ≠ 0 := fun p hp => (prime p hp).ne_zero
  have cop : Set.Pairwise (P : Set ℕ) Nat.Coprime := by
    intro p hp q hq h
    exact (Nat.coprime_primes (prime p hp) (prime q hq)).mpr h
  let r := Nat.chineseRemainderOfFinset a id P nz cop
  have lt : (r : ℕ) < ∏ p ∈ P, p := Nat.chineseRemainderOfFinset_lt_prod a id nz cop
  have test (p) (hp : p ∈ P) : p ∣ (r : ℕ) ↔ i ≠ pick p := by
    have eq := (r.property p hp).dvd_iff (dvd_refl p)
    rw [eq]
    by_cases hi : i = pick p
    · simp [a, hi, (prime p hp).not_dvd_one]
    · simp [a, hi]
  by_cases zero : (r : ℕ) = 0
  · refine ⟨∏ p ∈ P, p, by omega, le_rfl, ?_⟩
    intro p hp
    have hd : p ∣ ∏ q ∈ P, q := dvd_prod_of_mem id hp
    exact iff_of_true hd ((test p hp).mp (by rw [zero]; exact dvd_zero p))
  · exact ⟨r, by omega, lt.le, test⟩

theorem simultaneous_selection [Fintype I]
    (P : Finset ℕ) (prime : ∀ p ∈ P, p.Prime)
    (pick : ℕ → I) (f : ℕ → I → ℚ) (a : I → ℚ)
    (large : ∀ p ∈ P, ∀ i, padicNorm p (f p i) ≤ padicNorm p (f p (pick p)))
    (positive : ∀ p ∈ P, 0 < padicNorm p (f p (pick p))) :
    ∃ x : I → ℤ,
      (∀ i, 1 ≤ |x i| ∧ |x i| ≤ ↑(∏ p ∈ P, p)) ∧
      (∑ i, |a i|) ≤ (∑ i, a i * x i) ∧
      (∀ p ∈ P, padicNorm p (∑ i, f p i * x i) = padicNorm p (f p (pick p))) := by
  classical
  choose u hlo hhi divisibility using magnitude P prime pick
  let x : I → ℤ := fun i => if a i < 0 then -(u i : ℤ) else (u i : ℤ)
  have unit_test (p) (hp : p ∈ P) (i) : (p : ℤ) ∣ x i ↔ i ≠ pick p := by
    by_cases h : a i < 0 <;> simp [x, h, Int.natCast_dvd_natCast, divisibility i p hp]
  refine ⟨x, ?_, ?_, ?_⟩
  · intro i
    have h : |x i| = (u i : ℤ) := by
      by_cases h : a i < 0 <;> simp [x, h]
    rw [h]
    exact_mod_cast And.intro (hlo i) (hhi i)
  · apply sum_le_sum
    intro i _
    have hu : (1 : ℚ) ≤ u i := by exact_mod_cast hlo i
    by_cases h : a i < 0
    · simp only [x, if_pos h, Int.cast_neg, Int.cast_natCast, abs_of_neg h]
      nlinarith
    · simp only [x, if_neg h, Int.cast_natCast, abs_of_nonneg (le_of_not_gt h)]
      nlinarith
  · intro p hp
    letI : Fact p.Prime := ⟨prime p hp⟩
    let g := fun i => f p i * (x i : ℚ)
    have peak : padicNorm p (g (pick p)) = padicNorm p (f p (pick p)) := by
      dsimp [g]
      rw [padicNorm.mul,
          (padicNorm.int_eq_one_iff _).mpr (by simp [unit_test p hp]), mul_one]
    have rest : padicNorm p (∑ i ∈ univ.erase (pick p), g i) < padicNorm p (f p (pick p)) := by
      apply padicNorm.sum_lt' _ (positive p hp)
      intro i hi
      have small : padicNorm p (x i) < 1 :=
        (padicNorm.int_lt_one_iff _).mpr ((unit_test p hp i).mpr (mem_erase.mp hi).1)
      dsimp [g]
      rw [padicNorm.mul]
      exact (mul_le_mul_of_nonneg_right (large p hp i) (padicNorm.nonneg _)).trans_lt
        (mul_lt_of_lt_one_right (positive p hp) small)
    change padicNorm p (∑ i, g i) = _
    rw [← add_sum_erase _ _ (mem_univ (pick p))]
    rw [← peak] at rest
    rw [padicNorm.add_eq_max_of_ne rest.ne', max_eq_left rest.le, peak]

end InterpolationHeight
