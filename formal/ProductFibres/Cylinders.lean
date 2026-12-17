import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
The two-scale cap argument on coding cylinders. A first-stage
restriction need not consist of cylinders. We round it before
using a fresh restriction on each child law.
-/

namespace ProductFibres
variable {I : Type*}

/-- p is the mass of a prefix and r the part surviving the coarse
test. Discard the entire cylinder if less than half survives. -/
noncomputable def rounded (p r : ℝ) : ℝ := if p ≤ 2*r then p else 0

theorem rounded_bounds {p r : ℝ} (hp : 0 ≤ p) (hr : 0 ≤ r) (hrp : r ≤ p) :
    0 ≤ rounded p r ∧ rounded p r ≤ p ∧ rounded p r ≤ 2*r ∧
      p - rounded p r ≤ 2*(p-r) := by
  unfold rounded
  split <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- If the terminal test has failure rate at most b on each child,
the combined loss is at most twice the coarse loss plus b. -/
theorem combined_deletion [Fintype I] (p r s : I → ℝ) (ht : ∑ i, p i = 1)
    (hp : ∀ i, 0 ≤ p i) (hr : ∀ i, 0 ≤ r i) (hrp : ∀ i, r i ≤ p i)
    {a b : ℝ} (hb : 0 ≤ b) (hcoarse : 1 - ∑ i, r i ≤ a)
    (hfine : ∀ i, 1 - s i ≤ b) :
    1 - ∑ i, rounded (p i) (r i) * s i ≤ 2*a+b := by
  have h (i : I) : p i - rounded (p i) (r i) * s i ≤ 2*(p i - r i) + p i * b := by
    obtain ⟨hw, hw', -, hd⟩ := rounded_bounds (hp i) (hr i) (hrp i)
    have h1 := mul_le_mul_of_nonneg_left (hfine i) hw
    have h2 := mul_le_mul_of_nonneg_right hw' hb
    linarith
  have ht' := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    Finset.sum_sub_distrib, ht] at ht'
  linarith

/-- S consists of the cylinders meeting the coarse target. On each
one, m is the conditional mass hitting the fine target after deletion.
This argument needs no independence of the targets. -/
theorem two_scale_cap (p r m : I → ℝ) (S : Finset I)
    (hp : ∀ i, 0 ≤ p i) (hr : ∀ i, 0 ≤ r i) (hrp : ∀ i, r i ≤ p i)
    {A B : ℝ} (hB : 0 ≤ B) (hcoarse : ∑ i ∈ S, r i ≤ A)
    (hfine : ∀ i ∈ S, m i ≤ B) :
    ∑ i ∈ S, rounded (p i) (r i) * m i ≤ 2*A*B := by
  calc
    _ ≤ ∑ i ∈ S, 2*r i*B := by
      apply Finset.sum_le_sum
      intro i hi
      obtain ⟨hw, -, hw', -⟩ := rounded_bounds (hp i) (hr i) (hrp i)
      exact (mul_le_mul_of_nonneg_left (hfine i hi) hw).trans
        (mul_le_mul_of_nonneg_right hw' hB)
    _ ≤ _ := by
      rw [← Finset.sum_mul, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_right (by linarith only [hcoarse]) hB

end ProductFibres
