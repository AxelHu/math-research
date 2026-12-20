import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! At order two, one of the three exposed directions has a uniform
deficit whenever there are only two candidate assignments. -/
noncomputable section
namespace MixtureCosts

private theorem common_bound {x y u v : ℝ}
    (disk : x^2 + y^2 ≤ 1) (length : u^2 + v^2 ≤ (119 / 60 : ℝ)^2) :
    u*x + v*y ≤ 119 / 60 := by
  have bound := mul_le_mul_of_nonneg_left disk
    (add_nonneg (sq_nonneg u) (sq_nonneg v))
  nlinarith [sq_nonneg (u*y - v*x)]

private theorem split_bound {x y : ℝ} (disk : x^2 + y^2 ≤ 1) :
    (x + Real.sqrt 3*y)/2 ≤ 119/120 ∨
    (Real.sqrt 2*x + Real.sqrt 2*y)/2 ≤ 119/120 := by
  have s2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have s3 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have b2 : Real.sqrt 2 ≤ 14143/10000 := by nlinarith
  have b3 : Real.sqrt 3 ≤ 17321/10000 := by nlinarith
  have cross := mul_le_mul b2 b3 (Real.sqrt_nonneg 3) (by norm_num)
  have estimate := common_bound (u := (1 + Real.sqrt 2)/2)
    (v := (Real.sqrt 3 + Real.sqrt 2)/2) disk (by nlinarith)
  by_cases h : (x + Real.sqrt 3*y)/2 ≤ 119/120
  · exact Or.inl h
  · right
    linarith

private theorem outer_bound {x y : ℝ} (disk : x^2 + y^2 ≤ 1) :
    (x + Real.sqrt 3*y)/2 ≤ 119/120 ∨
    (y + Real.sqrt 3*x)/2 ≤ 119/120 := by
  have s3 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have b3 : Real.sqrt 3 ≤ 17321/10000 := by nlinarith
  have estimate := common_bound (u := (1 + Real.sqrt 3)/2)
    (v := (1 + Real.sqrt 3)/2) disk (by nlinarith)
  by_cases h : (x + Real.sqrt 3*y)/2 ≤ 119/120
  · exact Or.inl h
  · right
    linarith

/-- Choose a maximizing assignment for each direction. The same choice
must win at least twice, so one of the three normalized values is small. -/
theorem three_directions (x y : Bool → ℝ)
    (disk : ∀ i, x i ^ 2 + y i ^ 2 ≤ 1) (a b c : Bool) :
    (x a + Real.sqrt 3*y a)/2 ≤ 119/120 ∨
    (Real.sqrt 2*x b + Real.sqrt 2*y b)/2 ≤ 119/120 ∨
    (y c + Real.sqrt 3*x c)/2 ≤ 119/120 := by
  by_cases ab : a = b
  · subst b
    exact (split_bound (disk a)).imp_right Or.inl
  by_cases ac : a = c
  · subst c
    exact (outer_bound (disk a)).imp_right Or.inr
  have bc : b = c := by
    cases a <;> cases b <;> cases c <;> simp_all
  subst c
  have swapped : y b ^ 2 + x b ^ 2 ≤ 1 := by
    rw [add_comm]
    exact disk b
  right
  simpa only [add_comm (Real.sqrt 2 * y b)] using (split_bound swapped).symm

end MixtureCosts
