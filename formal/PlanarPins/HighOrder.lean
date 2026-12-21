import PlanarPins.Critical

/-! Bounds for the rounded trace order and the counting loss from the unit interval threshold. -/

noncomputable section
open Finset Real
open scoped Classical

namespace PlanarPins


namespace Line

variable {t : ℝ} (H : Line t)
include H

theorem order_bounds :
    700*rho t+2*margin t ≤ (momentOrder t:ℝ)*margin t ∧
    (momentOrder t:ℝ)*margin t < 700*rho t+3*margin t := by
  have hp := H.m
  have h : 0 < 700*rho t/margin t := div_pos (mul_pos (by norm_num) H.b) hp
  have hl := (div_le_iff₀ hp).mp (Nat.le_ceil (700*rho t/margin t))
  have hr := (lt_div_iff₀ hp).mp
    (show (⌈700*rho t/margin t⌉₊ : ℝ)-1 < 700*rho t/margin t by
      linarith only [Nat.ceil_lt_add_one h.le])
  unfold momentOrder
  push_cast
  exact ⟨by linarith only [hl],by linarith only [hr]⟩

theorem trace_gain :
    (2*(momentOrder t:ℝ)-2)*(-margin t/600) ≤ -7*rho t/3 := by
  linarith only [H.m,H.order_bounds.1]

theorem trace_cost :
    2*(momentOrder t:ℝ)*xi t ≤ 141*margin t/1000 := by
  have h : margin t ≤ rho t := min_le_left _ _
  have hl : (momentOrder t:ℝ)*margin t ≤ 703*rho t := by
    linarith only [h,H.order_bounds.2]
  have hh := mul_le_mul_of_nonneg_right hl H.m.le
  unfold xi
  rw [←mul_div_assoc,div_le_iff₀ (mul_pos (by norm_num) H.b)]
  linarith only [hh,mul_pos H.b H.m]

theorem list_slack :
    39*margin t/100+2*(momentOrder t:ℝ)*xi t ≤ 3*margin t/5 := by
  linarith only [H.m,H.trace_cost]

theorem norm_damping :
    -margin t/100+margin t/400+2*xi t < -margin t/150 ∧
    margin t/1000+8*eta t/3+margin t/150-margin t/48 ≤ -margin t/100 := by
  unfold eta
  exact ⟨by linarith only [H.m,H.x_le],by linarith only [H.m,H.x_le]⟩

end Line

end PlanarPins
