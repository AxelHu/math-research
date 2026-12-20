import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith

/-! Converting the fixed-line arithmetic estimate into a charge for
all medium intervals. Several primes may select the same interval. -/
namespace ReturnEntropy
open Finset

variable {ι π : Type*} [DecidableEq ι]

theorem line_charge (group : Finset ι) (primes : Finset π) (pick : π → ι)
    (b : ι → π → ℝ) (mass : ι → ℝ) (η h gap : ℝ)
    (hh : 0 ≤ h) (he : 0 ≤ η)
    (valid : ∀ j ∈ primes, pick j ∈ group)
    (pos : ∀ i ∈ group, ∀ j ∈ primes, 0 ≤ b i j)
    (small : ∀ i ∈ group, mass i ≤ 2*h)
    (large : ∀ i ∈ group, mass i = 0 ∨ η*h ≤ ∑ j ∈ primes, b i j)
    (line : (∑ i ∈ group, ∑ j ∈ primes, b i j) -
      (∑ j ∈ primes, b (pick j) j) ≤ gap + h) :
    η * (∑ i ∈ group, mass i) ≤ 2 * gap + 2 * (1 + η * primes.card) * h := by
  let chosen := primes.image pick
  have sub : chosen ⊆ group := image_subset_iff.mpr valid
  have cost : (∑ j ∈ primes, b (pick j) j) ≤
      ∑ i ∈ chosen, ∑ j ∈ primes, b i j := by
    rw [sum_comm (s := chosen)]
    refine sum_le_sum fun j hj => ?_
    exact single_le_sum (f := fun i => b i j) (fun i hi => pos i (sub hi) j hj)
      (mem_image_of_mem pick hj)
  have rest : (∑ i ∈ group \ chosen, ∑ j ∈ primes, b i j) ≤ gap + h := by
    rw [sum_sdiff_eq_sub sub]
    linarith only [cost, line]
  have rem : η * (∑ i ∈ group \ chosen, mass i) ≤ 2 * (gap+h) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left rest (by norm_num : (0:ℝ) ≤ 2))
    rw [mul_sum, mul_sum]
    refine sum_le_sum fun i hi => ?_
    have hm := (mem_sdiff.mp hi).1
    rcases large i hm with off | on
    · rw [off, mul_zero]
      exact mul_nonneg (by norm_num) (sum_nonneg (pos i hm))
    · linarith only [mul_le_mul_of_nonneg_left (small i hm) he, on]
  have short : (∑ i ∈ chosen, mass i) ≤ (primes.card:ℝ) * (2*h) := by
    have count : (chosen.card:ℝ) ≤ primes.card := Nat.cast_le.mpr card_image_le
    refine le_trans (sum_le_sum (s := chosen) fun i hi => small i (sub hi)) ?_
    rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right count (by positivity)
  rw [← sum_sdiff (f := mass) sub, mul_add]
  linarith only [rem, mul_le_mul_of_nonneg_left short he]

end ReturnEntropy
