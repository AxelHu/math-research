import EntropySecondOrder.MedianLoss
import EntropySecondOrder.Cost

/-!
# The exponential error for first-coordinate mass

The conclusion is uniform over the matrix size and the strength of the
penalty in the conditional-moment problem.
-/

noncomputable section
open scoped RealInnerProductSpace
open Real Filter Set

namespace EntropySecondOrder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
open MeasureTheory
open scoped Topology

namespace Flow

variable {P : Frame E} (U : Flow P)

variable [FiniteDimensional ℝ E]

/-- Proposition 3.1, with strict inequality. -/
theorem first_entry (h : U.Ends) (ha : U.Averaged) :
    1 - 63 * exp (-2 * U.mass) < 2 * U.B := by
  by_contra! hlo
  let v := exp (-U.mass)
  have hv : 0 < v := exp_pos _
  have hv₂ : exp (-2 * U.mass) = v^2 := by
    rw [show -2 * U.mass = -U.mass + -U.mass by ring,exp_add]
    exact (sq v).symm
  rw [hv₂] at hlo
  have hd : 63*v^2 ≤ U.delta := by unfold delta; linarith only [hlo]
  have hp : 0 ≤ U.delta := (show 0 ≤ 63*v^2 by positivity).trans hd
  have hq : U.delta ≤ 1 := by
    have h₀ : 0 ≤ U.B := integral_nonneg (fun t => (U.q_bounds t).1)
    unfold delta
    linarith only [h₀]
  obtain ⟨r,hr⟩ := U.minimum h
  have hb : U.x r ≤ exp 1 * v := by
    rw [← exp_add, ← sub_eq_add_neg]
    exact U.min_exp h hr hp
  have hx := low_minimum hv.le hb hq hd
  have ht := U.tent_cost h hx
  have hl := (U.median_loss h ha).trans (add_le_add_left ht _)
  have hh := high_cost hv hb hd hl
  have H := U.backward h
  rw [exp_add, hv₂] at H
  exact (not_lt.mpr hd) (H.trans_lt (by
    rw [show 2 * (v^2 * exp (2 * ∫ t, U.loss t)) =
      (2 * exp (2 * ∫ t, U.loss t)) * v^2 by ring]
    exact mul_lt_mul_of_pos_right hh (pow_pos hv 2)))

end Flow

end EntropySecondOrder
