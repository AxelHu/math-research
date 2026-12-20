import RotatingProducts.Transport

/-! Lemma 3.1 in matrix form, including the two exterior basis changes.
The assumption and conclusion use coordinate norms over an arbitrary
normed field. -/

noncomputable section

namespace RotatingProducts

open Finset

variable {n : ℕ} {𝕜 : Type*} [NormedField 𝕜] {C : ℝ} {X Y : Chart 𝕜 n}

def middleCost (n : ℕ) (C : ℝ) :=
  budget n (workingCost n C) n * C ^ 2

def quotientCost (n : ℕ) (C : ℝ) :=
  (n : ℝ) * ((n * (C * middleCost n C)) * C)

theorem middle_bound (hc : 1 ≤ C) (hX : X.Bounded C) (hY : Y.Bounded C)
    (comp : Comparable X Y C) (out : CommonOutputs X Y C) :
    BoundedEntries
      (Matrix.diagonal (fun i => (Y.d i)⁻¹) * (Y.Q' * X.Q) * Matrix.diagonal X.d)
      (middleCost n C) := by
  have hc0 := zero_le_one.trans hc
  have hwork : 0 ≤ workingCost n C := hc0.trans (le_max_of_le_left (le_max_left ..))
  have h := compare_bases hc hX hY comp out
  intro j i
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, norm_mul, norm_mul, norm_inv,
      ← div_eq_inv_mul, div_mul_eq_mul_div, div_le_iff₀ (norm_pos_iff.mpr (Y.nz j))]
  apply (h.entries i j).trans
  unfold middleCost
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (comp.scale hc0 j) (budget_nonneg hwork _)

/-- Matrix quotient estimate in every finite dimension. In each degree
with a large gap, a single arbitrary exterior vector must pass the two
inverse tests. The bound depends only on n and C. -/
theorem quotient (hc : 1 ≤ C) (hX : X.Bounded C) (hY : Y.Bounded C)
    (comp : Comparable X Y C) (out : CommonOutputs X Y C) :
    BoundedEntries (Y.inverse * X.matrix) (quotientCost n C) := by
  have hc0 := zero_le_one.trans hc
  have hwork : 0 ≤ workingCost n C := hc0.trans (le_max_of_le_left (le_max_left ..))
  have hmid : 0 ≤ middleCost n C :=
    mul_nonneg (budget_nonneg hwork _) (sq_nonneg _)
  have hm := middle_bound hc hX hY comp out
  have h := (hY.P.mul hm hc0).mul hX.P'
    (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hc0 hmid))
  have he : Y.inverse * X.matrix =
      Y.P * (Matrix.diagonal (fun i => (Y.d i)⁻¹) * (Y.Q' * X.Q) * Matrix.diagonal X.d) *
        X.P' := by simp only [Chart.inverse, Chart.matrix, Matrix.mul_assoc]
  rw [he]
  exact h

end RotatingProducts
