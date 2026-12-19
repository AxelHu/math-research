import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The real inequalities in the incidence argument.
The Jordan data enter only through their two counting estimates. -/

namespace QuadraticRank.Incidence

variable {n m l t h θ s : ℝ}

/-- Convexity in the multiplicity of the zero eigenvalue, with the
two endpoint bounds kept separate. -/
theorem split_zero (ht : 0 ≤ t) (htm : t ≤ m)
    (hj : 4 * h ≤ 2 * t * (n - m) + (m - t)^2) :
    4 * h ≤ 2 * m * (n - m) ∨ 4 * h ≤ m^2 := by
  have secant := mul_nonneg ht (sub_nonneg.mpr htm)
  rcases le_total m (2 * (n - m)) with h₁ | h₁
  · left
    linarith only [hj,secant,mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr htm)]
  · right
    linarith only [hj,secant,mul_le_mul_of_nonneg_left h₁ ht]

/-- A bound retaining the constant term even when the maximum rank
equals the source dimension. -/
theorem weighted (hm : 1 ≤ m) (hl : m ≤ l) (hn : l ≤ n)
    (hθ : 2 * n * θ = 2 * n - l + 1)
    (hs : 2 * s ≤ m * (2 * l - m - 1)) :
    4 * n * θ * s ≤ m * (2*n^2 - n*(m-1) - m - 1) := by
  have factor : 0 ≤ 2 * n - l + 1 := by linarith
  have hp : 0 ≤ m * ((n-l) * (2*(n-l+1) + m + 1)) :=
    mul_nonneg (by linarith) (mul_nonneg (sub_nonneg.mpr hn) (by linarith))
  linarith only [hp,congrArg (fun y : ℝ => y * (2*s)) hθ,
    mul_le_mul_of_nonneg_left hs factor]

/-- The strict gap is uniform in the sense needed for every c ≥ 3. -/
theorem strict_gap (hm : 1 ≤ m) (hl : m ≤ l) (hn : l ≤ n)
    (hθ : 2 * n * θ = 2 * n - l + 1)
    (hs : 2 * s ≤ m * (2 * l - m - 1))
    (ht : 0 ≤ t) (htm : t ≤ m)
    (hj : 4 * h ≤ 2 * t * (n - m) + (m - t)^2) :
    m / 2 < (m*n - m*(m-1)/2 - h) - θ*s := by
  have hmn : m ≤ n := hl.trans hn
  have hm' : 0 < m := by linarith
  have hn' := hm'.trans_le hmn
  have bound := weighted hm hl hn hθ hs
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 4*n by positivity)
  rcases split_zero ht htm hj with a | b
  · have pos : 0 < m * (n*(m-1) + m + 1) :=
      mul_pos hm' (by linarith [mul_nonneg hn'.le (sub_nonneg.mpr hm)])
    linarith only [pos,bound,mul_le_mul_of_nonneg_left a hn'.le]
  · have hn₁ : 0 ≤ 2*n-1 := by linarith
    have pos : 0 < m * ((2*n-1)*(n-m) + 1) :=
      mul_pos hm' (by linarith [mul_nonneg hn₁ (sub_nonneg.mpr hmn)])
    linarith only [pos,bound,mul_le_mul_of_nonneg_left b hn'.le]

end QuadraticRank.Incidence
