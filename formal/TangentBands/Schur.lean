import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A finite Schur inequality with nonuniform masses. No cardinality or
uniform lower bound for individual mass is used. -/

namespace TangentBands

variable {I : Type*} [Fintype I]

theorem schur (w : I → ℝ) (k : I → I → ℝ) (a : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hk : ∀ i j, 0 ≤ k i j)
    (hs : ∀ i j, k i j = k j i) {C : ℝ}
    (h : ∀ i, ∑ j, w j * k i j ≤ C) :
    ∑ i, ∑ j, w i * w j * k i j * a i * a j ≤
      C * ∑ i, w i * (a i)^2 := by
  have hr : ∑ i, ∑ j, w i * w j * k i j * (a i)^2 ≤
      C * ∑ i, w i * (a i)^2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    apply le_trans _ (mul_le_mul_of_nonneg_right (h i)
      (mul_nonneg (hw i) (sq_nonneg _)))
    rw [Finset.sum_mul]
    exact le_of_eq (Finset.sum_congr rfl fun j _ => by ring)
  have ht : ∑ i, ∑ j, w i * w j * k i j * (a j)^2 ≤
      C * ∑ i, w i * (a i)^2 := by
    rw [Finset.sum_comm]
    apply le_trans _ hr
    refine le_of_eq (Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => ?_)
    rw [hs j i, mul_comm (w j)]
  have h2 : 2*(∑ i, ∑ j, w i * w j * k i j * a i * a j) ≤
      C * (∑ i, w i * (a i)^2) + C * (∑ i, w i * (a i)^2) := by
    apply le_trans _ (add_le_add hr ht)
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have hh := mul_nonneg (mul_nonneg (mul_nonneg (hw i) (hw j)) (hk i j))
      (sq_nonneg (a i-a j))
    linarith only [hh]
  linarith only [h2]

theorem bilinear (w : I → ℝ) (k : I → I → ℝ) (a : I → ℝ)
    (b : I → I → ℂ)
    (hw : ∀ i, 0 ≤ w i) (hk : ∀ i j, 0 ≤ k i j)
    (hs : ∀ i j, k i j = k j i) {C : ℝ}
    (h : ∀ i, ∑ j, w j * k i j ≤ C)
    (hb : ∀ i j, ‖b i j‖ ≤ k i j * a i * a j) :
    ‖∑ i, ∑ j, (↑(w i * w j) : ℂ) * b i j‖ ≤
      C * ∑ i, w i * (a i)^2 := by
  apply (norm_sum_le _ _).trans
  apply le_trans _ (schur w k a hw hk hs h)
  refine Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans
    (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_mul, Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hw i) (hw j))]
  convert mul_le_mul_of_nonneg_left (hb i j) (mul_nonneg (hw i) (hw j)) using 1
  ring

end TangentBands
