import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Finite inequalities for the square-root cover. Here r is the sum of
the orders, n counts the sections with positive order and m is
the degree. No result about the existence of a geometric model is
formalized here.
-/

namespace QuadraticProgressions
open Finset

/-- The lower bound on support from the Wronskian in genus zero. -/
theorem support {m N : ℝ} (h : 4*(4*m) - 2*N ≤ 12*m-6) : 2*m + 3 ≤ N := by
  linarith

/-- One fixed coefficient works uniformly in all degrees m ≥ 3. -/
theorem base_budget {ι : Type*} (S : Finset ι) (m η : ℝ) (r n : ι → ℝ)
    (large : 3 ≤ m) (eps : 0 ≤ η) (small : η ≤ 1/48)
    (orders : ∀ i ∈ S, 0 ≤ r i)
    (order : ∀ i ∈ S, n i ≤ r i) (count : ∀ i ∈ S, n i ≤ 2)
    (deg : ∑ i ∈ S, r i = 4*m)
    (wronskian : 4*(4*m) - 2*(∑ i ∈ S, n i) ≤ 12*m-6) :
    η*m + (∑ i ∈ S, max 0 ((1+η)/4*r i - 1)) < m-2 := by
  have loc (i : ι) (hi : i ∈ S) :
      max 0 ((1+η)/4*r i - 1) ≤ (1+η)/4*r i - (1/4)*n i := by
    apply max_le
    · nlinarith [order i hi, orders i hi]
    · linarith [count i hi]
  have total := sum_le_sum loc
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum, deg] at total
  nlinarith [support wronskian]

/-- Finite contact of k strict transforms only costs extra when all
four meet; in that case the charge is exactly η. -/
theorem finite_contacts (k : ℕ) (hk : k ≤ 4) {η : ℝ}
    (small : η ≤ 1/48) :
    (if k = 4 then -η else (0:ℝ)) ≤ 1 - k*((1+η)/4) := by
  split
  · rename_i h
    rw [h]
    push_cast
    linarith
  · have h3 : (k:ℝ) ≤ 3 := by exact_mod_cast (show k ≤ 3 by omega)
    nlinarith [Nat.cast_nonneg (α := ℝ) k]

/-- Along the infinity section, the total deficit at every depth is
bounded by the same initial multiplicity charge. -/
theorem infinity_contacts {ι : Type*} (S : Finset ι) (r : ι → ℝ) (j a : ℝ)
    (ha : 0 ≤ a) :
    -max 0 (a*(∑ i ∈ S, r i)-1) ≤ 1-a*(∑ i ∈ S, min j (r i)) := by
  have h : (∑ i ∈ S, min j (r i)) ≤ ∑ i ∈ S, r i :=
    sum_le_sum fun i _ => min_le_right _ _
  linarith [mul_le_mul_of_nonneg_left h ha, le_max_right 0 (a*(∑ i ∈ S, r i)-1)]

/-- If two coordinates on an affine line project to a constant
ratio of shifted squares, the ratio is one and their linear
coefficients agree up to a common sign. -/
theorem proportional {a b c d z r : ℚ} (nz : z ≠ 0) (ha : a ≠ 0)
    (top : a^2 = r*c^2) (mid : a*b = r*c*d) (bot : b^2+z = r*(d^2+z)) :
    r = 1 ∧ ((a=c ∧ b=d) ∨ (a = -c ∧ b = -d)) := by
  have e : a^2*(b^2-r*d^2) = 0 := by
    calc
      _ = (a*b)^2 - a^2*r*d^2 := by ring
      _ = 0 := by rw [mid,top];ring
  have b2 : b^2-r*d^2 = 0 := (mul_eq_zero.mp e).resolve_left (pow_ne_zero _ ha)
  have re : (r-1)*z = 0 := by linarith
  have r1 := sub_eq_zero.mp ((mul_eq_zero.mp re).resolve_right nz)
  refine ⟨r1,?_⟩
  rw [r1,one_mul] at top mid
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp top with h|h
  · left
    exact ⟨h, mul_left_cancel₀ ha (by rw [mid,h])⟩
  · right
    exact ⟨h, mul_left_cancel₀ ha (by rw [mid,h];ring)⟩

end QuadraticProgressions
