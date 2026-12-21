import CutOverlaps.Comparable
import CutOverlaps.FrameGeometry

/-! The coarse report controls derivatives at a common site.
Only its accuracy at two distinct points is used. -/

noncomputable section
open Set MobiusOverlaps.Cuts
namespace CutOverlaps.TestGeometry
open Components Angles Phase

variable {𝕜 A : Type*} [RCLike 𝕜] [Nonempty A] {g : A → 𝕜 → 𝕜}
    {I J Z : Set 𝕜} {x y : 𝕜} {b j : ℕ} {ε : ℝ}

theorem cancel_period (j : ℕ) : (2:ℝ)^j * period j = 1 := by
  rw [period,tolerance_nat,one_div,inv_pow,mul_inv_cancel₀ (by positivity)]

theorem secant_side {a b d P Q M : ℝ} (pos : 0 < d) (nn : 0 ≤ M)
    (left : a*d ≤ M*P) (right : Q ≤ M*b*d)
    (close : P ≤ Q + 2*ε) (small : 2*ε ≤ b*d) :
    a ≤ M*(M+1)*b := by
  apply le_of_mul_le_mul_right _ pos
  exact left.trans ((mul_le_mul_of_nonneg_left
    (close.trans (add_le_add right small)) nn).trans_eq (by ring))

variable (d : Distortion.Data g Z)

theorem floor_derivative (u : Word A b) (hx : x ∈ Z) (cost : d.C^b ≤ (2:ℝ)^j) :
    period j ≤ ‖deriv (product g u) x‖ := by
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 2^j)
  rw [cancel_period]
  exact (d.derivative_lower b (extend u) hx).trans
    (mul_le_mul_of_nonneg_right cost (norm_nonneg _))

theorem threshold (u : Word A b) (hx : x ∈ Z)
    (cost : d.C^b ≤ (2:ℝ)^j) (small : 2*period j ≤ dist y x) :
    2*period (2*j) ≤ ‖deriv (product g u) x‖ * dist y x := by
  rw [two_mul j,period_add,←mul_assoc,mul_comm (2*period j)]
  exact mul_le_mul (floor_derivative d u hx cost) small
    (mul_nonneg zero_le_two (period_pos _).le) (norm_nonneg _)

theorem compare_at (u v : Word A b) (hx : x ∈ Z) (hy : y ∈ Z) (apart : y ≠ x)
    (one : dist (product g u x) (product g v x) ≤ period (2*j))
    (two : dist (product g u y) (product g v y) ≤ period (2*j))
    (cost : d.C^b ≤ (2:ℝ)^j) (small : 2*period j ≤ dist y x) :
    Comparable (d.maximum*(d.maximum+1))
      ‖deriv (product g u) x‖ ‖deriv (product g v) x‖ := by
  have nn := zero_le_one.trans d.large
  have pos := dist_pos.mpr apart
  have a := d.bilipschitz b (extend u) hx hy
  have c := d.bilipschitz b (extend v) hx hy
  have triangle (u v : Word A b)
      (one : dist (product g u x) (product g v x) ≤ period (2*j))
      (two : dist (product g u y) (product g v y) ≤ period (2*j)) :
      dist (product g u y) (product g u x) ≤
        dist (product g v y) (product g v x) + 2*period (2*j) := by
    rw [dist_comm] at one
    linarith only [one,two,dist_triangle (product g u y) (product g v y) (product g u x),
      dist_triangle (product g v y) (product g v x) (product g u x)]
  refine ⟨by positivity,norm_nonneg _,norm_nonneg _,?_,?_⟩
  · exact secant_side pos nn a.2 c.1 (triangle u v one two) (threshold d v hx cost small)
  rw [dist_comm] at one two
  exact secant_side pos nn c.2 a.1 (triangle v u one two) (threshold d u hx cost small)

end CutOverlaps.TestGeometry
