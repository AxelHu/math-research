import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shell allocation of disjoint cell sums

Use any finite nonnegative convolution kernel with row and column
sums bounded by R. The two allocations have unit square mass in
opposite directions.
-/

namespace FourierEnvelopes

noncomputable section
open Finset

variable {I H : Type*} [Fintype I] [Fintype H]

structure Allocation (W : H → H → ℝ) (A D : I → H → ℝ) (R : ℝ) : Prop where
  nonneg : 0 ≤ R
  kernel : ∀ h k, 0 ≤ W h k
  row : ∀ h, ∑ k, W h k ≤ R
  column : ∀ k, ∑ h, W h k ≤ R
  coefficients : ∀ i, ∑ k, (A i k)^2 ≤ 1
  capacities : ∀ k, ∑ i, (D i k)^2 ≤ 1

def profile (W : H → H → ℝ) (A D : I → H → ℝ) (i : I) (h : H) : ℝ :=
  ∑ k, W h k * (A i k * D i k)

variable {W : H → H → ℝ} {A D : I → H → ℝ} {R : ℝ}

namespace Allocation

theorem weighted (p : Allocation W A D R) (i : I) (h : H) :
    (profile W A D i h)^2 ≤ R * ∑ k, W h k * ((A i k)^2 * (D i k)^2) := by
  apply le_trans _ (mul_le_mul_of_nonneg_right (p.row h)
    (sum_nonneg fun k _ => mul_nonneg (p.kernel h k)
      (mul_nonneg (sq_nonneg _) (sq_nonneg _))))
  apply sum_sq_le_sum_mul_sum_of_sq_eq_mul univ (fun k _ => p.kernel h k)
    (fun k _ => mul_nonneg (p.kernel h k) (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
  intro k _
  ring

theorem row_sq (p : Allocation W A D R) (i : I) :
    ∑ h, (profile W A D i h)^2 ≤ R^2 := by
  have hD (k : H) : (D i k)^2 ≤ 1 :=
    (single_le_sum (f := fun j => (D j k)^2) (fun _ _ => sq_nonneg _)
      (mem_univ i)).trans (p.capacities k)
  calc
    _ ≤ ∑ h, R * ∑ k, W h k * ((A i k)^2 * (D i k)^2) :=
      sum_le_sum fun h _ => p.weighted i h
    _ = R * ∑ k, (∑ h, W h k) * ((A i k)^2 * (D i k)^2) := by
      rw [← mul_sum, sum_comm]
      simp_rw [sum_mul]
    _ ≤ R * ∑ k, R * (A i k)^2 := by
      apply mul_le_mul_of_nonneg_left _ p.nonneg
      refine sum_le_sum fun k _ => ?_
      exact mul_le_mul (p.column k) (mul_le_of_le_one_right (sq_nonneg _) (hD k))
        (mul_nonneg (sq_nonneg _) (sq_nonneg _)) p.nonneg
    _ ≤ _ := by
      rw [← mul_sum, ← mul_assoc, ← sq]
      exact mul_le_of_le_one_right (sq_nonneg _) (p.coefficients i)

theorem column_sq (p : Allocation W A D R) (h : H) :
    ∑ i, (profile W A D i h)^2 ≤ R^2 := by
  have hA (i : I) (k : H) : (A i k)^2 ≤ 1 :=
    (single_le_sum (f := fun j => (A i j)^2) (fun _ _ => sq_nonneg _)
      (mem_univ k)).trans (p.coefficients i)
  calc
    _ ≤ ∑ i, R * ∑ k, W h k * ((A i k)^2 * (D i k)^2) :=
      sum_le_sum fun i _ => p.weighted i h
    _ = R * ∑ k, W h k * ∑ i, (A i k)^2 * (D i k)^2 := by
      rw [← mul_sum, sum_comm]
      simp_rw [mul_sum]
    _ ≤ R * ∑ k, W h k := by
      apply mul_le_mul_of_nonneg_left _ p.nonneg
      refine sum_le_sum fun k _ => ?_
      apply mul_le_of_le_one_right (p.kernel h k)
      exact (sum_le_sum fun i _ => mul_le_of_le_one_left (sq_nonneg _) (hA i k)).trans
        (p.capacities k)
    _ ≤ _ := by rw [sq]; exact mul_le_mul_of_nonneg_left (p.row h) p.nonneg

end Allocation

end
end FourierEnvelopes
