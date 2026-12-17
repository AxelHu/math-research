import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The normalized extra row and the dyadic summation in the bulk.
The row may depend on the frequency. -/

namespace TangentBands

open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Subtract an old-row contribution. Only the excursion on a single
unit kernel vector is required to detect the transverse scale. -/
theorem transverse (n w e x : E) (he : ‖e‖ = 1)
    (h₀ : ⟪w,e⟫ = 0) {a C D : ℝ}
    (h₁ : a ≤ |⟪n,e⟫|) (h₂ : |⟪n,x⟫| ≤ D) (h₃ : |⟪w,x⟫| ≤ C)
    (ha : 0 < a) :
    a ≤ ‖n-w‖ ∧ |⟪‖n-w‖⁻¹ • (n-w),x⟫| ≤ (D+C)/a := by
  have h : a ≤ ‖n-w‖ := by
    have hh := abs_real_inner_le_norm (n-w) e
    rw [inner_sub_left,h₀,sub_zero,he,mul_one] at hh
    exact h₁.trans hh
  refine ⟨h, ?_⟩
  have hp := ha.trans_le h
  rw [real_inner_smul_left, abs_mul, abs_inv, abs_of_pos hp, ← div_eq_inv_mul,
      inner_sub_left]
  have hsub := abs_sub ⟪n,x⟫ ⟪w,x⟫
  exact div_le_div₀ ((abs_nonneg _).trans (hsub.trans (add_le_add h₂ h₃)))
    (hsub.trans (add_le_add h₂ h₃)) ha h

private theorem geom (n : ℕ) :
    (∑ i ∈ Finset.range n, ((1:ℝ)/2)^i) + 2*((1:ℝ)/2)^n = 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,pow_succ]
    linarith

/-- Kernel decay 2^(-2j) compensates the cost of a length-2^j
interval even when there are no restrictions on the number of atoms. -/
theorem shells {I : Type*} [Fintype I]
    (p k : I → ℝ) (cost : ℕ → ℝ) (n : ℕ) {B : ℝ}
    (hB : 0 ≤ B) (cover : (∑ i, p i * k i) ≤
      ∑ j ∈ Finset.range n, ((1:ℝ)/2)^(2*j) * cost j)
    (cap : ∀ j < n, cost j ≤ B * 2^j) :
    ∑ i, p i * k i ≤ B * 2 := by
  apply cover.trans
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (show (∑ i ∈ Finset.range n, ((1:ℝ)/2)^i) ≤ 2 by
      have h : 0 ≤ 2*((1:ℝ)/2)^n := by positivity
      linarith only [geom n,h]) hB)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  apply (mul_le_mul_of_nonneg_left (cap j (Finset.mem_range.mp hj))
    (by positivity : 0 ≤ ((1:ℝ)/2)^(2*j))).trans
  rw [pow_mul, mul_left_comm, ← mul_pow]
  norm_num

end TangentBands
