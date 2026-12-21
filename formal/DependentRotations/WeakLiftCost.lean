import DependentRotations.WeakAlgebraPath

/-!
# A sharp obstruction to lowering the cost per unit of displacement
-/

noncomputable section
namespace DependentRotations.Mixing.Two
open Single
open scoped commutatorElement

variable {K : Type*} [Group K] {d : K → K → ℝ}

/-- If the two first entries are of order s, no selection based at
the identity can have a cost per unit displacement of order o(1/s). -/
theorem necessary_cost (hd : BracketDistance d) {a b u v x : K} {M s R : ℝ}
    (ha : d a 1 + d b 1 ≤ M * s) (he : ⁅a,u⁆ * ⁅b,v⁆ = x) (hx : 0 < d x 1)
    (hp : d u 1 + d v 1 ≤ R * d x 1) :
    1 ≤ 2 * M * s * R := by
  have ht : d x 1 ≤ 2 * d a 1 * d u 1 + 2 * d b 1 * d v 1 := by
    have h := hd.mul_le ⁅a,u⁆ 1 ⁅b,v⁆ 1
    rw [one_mul, he] at h
    exact h.trans (add_le_add (hd.quadratic a u) (hd.quadratic b v))
  have hM : 0 ≤ M * s := (add_nonneg (hd.nonneg _ _) (hd.nonneg _ _)).trans ha
  apply le_of_mul_le_mul_right _ hx
  rw [one_mul]
  calc
    d x 1 ≤ 2 * (d a 1 + d b 1) * (d u 1 + d v 1) := by
      linarith [mul_nonneg (hd.nonneg a 1) (hd.nonneg v 1),
        mul_nonneg (hd.nonneg b 1) (hd.nonneg u 1)]
    _ ≤ 2 * (M * s) * (R * d x 1) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left ha (by norm_num)) hp
        (add_nonneg (hd.nonneg _ _) (hd.nonneg _ _)) (by positivity)
    _ = 2 * M * s * R * d x 1 := by ring

end DependentRotations.Mixing.Two
