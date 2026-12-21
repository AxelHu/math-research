import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A length-uniform bound for a Gaussian profile and a local limit error. -/

namespace SmoothDissonance.Renewal

noncomputable def primitive (x : ℝ) := x / (1 + |x|)

theorem primitive_le (x : ℝ) : primitive x ≤ 1 := by
  rw [primitive, div_le_iff₀ (by positivity)]
  linarith [le_abs_self x]

theorem neg_le_primitive (x : ℝ) : -1 ≤ primitive x := by
  rw [primitive, le_div_iff₀ (by positivity)]
  linarith [neg_abs_le x]

private theorem cross (x y : ℝ) (h : x ≤ y) : x * |y| ≤ y * |x| := by
  rcases le_total 0 x with hpos | hneg
  · rw [abs_of_nonneg hpos, abs_of_nonneg (hpos.trans h), mul_comm]
  rcases le_total 0 y with hy | hy
  · exact le_trans (mul_nonpos_of_nonpos_of_nonneg hneg (abs_nonneg _))
      (mul_nonneg hy (abs_nonneg _))
  rw [abs_of_nonpos hneg, abs_of_nonpos hy]
  exact le_of_eq (by ring)

theorem increment (x d : ℝ) (hd : 0 < d) (hd' : d ≤ 1) :
    d * Real.exp (-(x^2)) ≤ 4 * (primitive (x+d) - primitive x) := by
  have hx : 0 < 1 + |x| := by positivity
  have hy : 0 < 1 + |x+d| := by positivity
  have hprod : (1+|x|)*(1+|x+d|) ≤ 4 * Real.exp (x^2) := by
    have htri : 1+|x+d| ≤ 2+|x| := by
      have t := abs_add_le x d
      rw [abs_of_pos hd] at t
      linarith
    calc
      _ ≤ (1+|x|)*(2+|x|) := mul_le_mul_of_nonneg_left htri hx.le
      _ ≤ 4 * (x^2+1) := by nlinarith [sq_abs x, sq_nonneg (|x|-1), sq_nonneg x]
      _ ≤ _ := by linarith [Real.add_one_le_exp (x^2)]
  have hinc : d/((1+|x|)*(1+|x+d|)) ≤ primitive (x+d) - primitive x := by
    unfold primitive
    field_simp
    linarith [cross x (x+d) (by linarith)]
  apply le_trans _ (mul_le_mul_of_nonneg_left hinc (by norm_num : (0:ℝ) ≤ 4))
  rw [Real.exp_neg]
  have he := Real.exp_pos (x^2)
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left hprod hd.le]

theorem gaussian_sum (x d : ℝ) (hd : 0 < d) (hd' : d ≤ 1) (M : ℕ) :
    ∑ m ∈ Finset.range M, d * Real.exp (-((x+m*d)^2)) ≤ 8 := by
  let f := fun i : ℕ => primitive (x + i*d)
  calc
    _ ≤ ∑ m ∈ Finset.range M, 4 * (f (m+1) - f m) := by
      apply Finset.sum_le_sum
      intro m _
      have hi := increment (x + (m:ℝ)*d) d hd hd'
      have heq : x + (↑(m+1 : ℕ) : ℝ)*d = x + m*d + d := by push_cast; ring
      dsimp [f]
      rw [heq]
      exact hi
    _ = 4 * (f M - f 0) := by rw [← Finset.mul_sum, Finset.sum_range_sub]
    _ ≤ 8 := by
      have hu : f M ≤ 1 := primitive_le _
      have hl : -1 ≤ f 0 := neg_le_primitive _
      linarith

/-- Lengths outside the allowed interval can be given zero mass. -/
theorem stopped_bound (mass : ℕ → ℝ) (x d e L : ℝ) (M : ℕ)
    (hd : 0 < d) (hd' : d ≤ 1) (hL : 0 ≤ L)
    (h : ∀ m < M, mass m ≤ L * (d * Real.exp (-((x+m*d)^2)) + e)) :
    ∑ m ∈ Finset.range M, mass m ≤ L * (8 + M*e) := by
  calc
    _ ≤ ∑ m ∈ Finset.range M, L * (d * Real.exp (-((x+m*d)^2)) + e) :=
      Finset.sum_le_sum fun m hm => h m (Finset.mem_range.mp hm)
    _ ≤ _ := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
      apply mul_le_mul_of_nonneg_left _ hL
      simpa using add_le_add_left (gaussian_sum x d hd hd' M) ((M:ℝ)*e)

end SmoothDissonance.Renewal
