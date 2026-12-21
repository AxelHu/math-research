import CutOverlaps.QuotientBound

/-! A primitive pair estimate. The scalar V normalizes the outer
derivative. The field element a is a dyadic power, p is the change
in the proposed product, and f is the contrast at the actual input. -/

noncomputable section
namespace CutOverlaps.Amplitude

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {a d g x f p : 𝕜} {C u t h V : ℝ}

structure Test (a d g x f p : 𝕜) (C u t h V : ℝ) : Prop where
  big : 1 ≤ C
  pos : 0 ≤ u
  mesh : u ≤ h
  unit : h ≤ 1
  normal : 0 ≤ V
  outer : 1 ≤ C*(V*‖d‖)
  derivative : ‖a‖*V*‖d*g‖ ≤ C
  upper : ‖a‖*V*‖f‖ ≤ C*u
  lower : u*t ≤ C*(‖a‖*V*‖f‖)
  distance : ‖a‖*V*‖p‖ ≤ C*‖x‖
  inverse : ‖x‖ ≤ C*(‖a‖*V*‖p‖)
  fine : ‖a‖*V*‖p-f‖ ≤ u*h
  small : 2*C*(‖a‖*V*‖p-f‖) ≤ u*t
  linear : ‖p-x*(d*g)‖ ≤ C*‖x‖^2*‖d*g‖

namespace Test

variable (w : Test a d g x f p C u t h V)

include w in
theorem location : ‖x‖ ≤ multiplier C*u ∧ u*t ≤ multiplier C*‖x‖ := by
  have nn := mul_nonneg (norm_nonneg a) w.normal
  refine positions w.big w.pos (w.fine.trans (mul_le_of_le_one_right w.pos w.unit))
    w.small w.upper w.lower ?_ ?_ w.distance w.inverse
  · rw [←mul_add,add_comm ‖f‖]
    exact mul_le_mul_of_nonneg_left (norm_le_norm_sub_add p f) nn
  rw [←mul_add,add_comm ‖p‖,norm_sub_rev]
  exact mul_le_mul_of_nonneg_left (norm_le_norm_sub_add f p) nn

include w in
theorem residual : ‖x*(a*g)-a*(f/d)‖ ≤ C*remainder C*u*h := by
  have c := zero_le_one.trans w.big
  have nn := mul_nonneg (norm_nonneg a) w.normal
  have price := residual_cost w.big w.pos w.mesh (norm_nonneg _) w.location.1
    w.derivative w.fine
  have triangle := norm_sub_le_norm_sub_add_norm_sub (x*(d*g)) p f
  rw [norm_sub_rev (x*(d*g)) p,add_comm] at triangle
  rw [mul_assoc C (remainder C),mul_assoc C]
  apply clear_residual c w.outer
  apply (mul_le_mul_of_nonneg_left (triangle.trans (add_le_add le_rfl w.linear)) nn).trans
  rw [mul_add]
  exact le_trans (by ring_nf; exact le_rfl :
    ‖a‖*V*‖p-f‖ + ‖a‖*V*(C*‖x‖^2*‖d*g‖) ≤
      ‖a‖*V*‖p-f‖ + C*‖x‖^2*(‖a‖*V*‖d*g‖))
    price

end Test
end CutOverlaps.Amplitude
