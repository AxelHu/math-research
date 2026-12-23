import CutOverlaps.PacketGainBlDivide
import CutOverlaps.PacketGainBlWindow

/-! Logarithmic cost of a removed zero at a positive distance.
Only the elementary inequality log t ≤ t − 1 is used. -/

noncomputable section
open Set Metric Complex InnerProductSpace
namespace DistinctPressure.PacketGain.Localization

variable {c z y w : ℂ} {r R A B : ℝ} {f : ℂ → ℂ}

variable {x : ℂ} {ε : ℝ}

theorem log_distance (pos : 0 < ε) (left : ε ≤ dist y x) (right : ε ≤ dist z x) :
    Real.log (dist y x) - Real.log (dist z x) ≤ dist y z / ε := by
  have ly := pos.trans_le left
  have lz := pos.trans_le right
  rw [←Real.log_div ly.ne' lz.ne']
  refine (Real.log_le_sub_one_of_pos (div_pos ly lz)).trans ?_
  rw [div_sub_one lz.ne']
  exact (div_le_div_of_nonneg_right (sub_le_iff_le_add.mpr (dist_triangle y z x)) lz.le).trans
    (div_le_div_of_nonneg_left dist_nonneg pos right)

theorem log_equation (hr : 0 < r) (hz : f z = 0) (away : 0 < dist w z)
    (live : 0 < ‖remove r z f w‖) :
    0 < ‖f w‖ ∧ Real.log ‖f w‖ =
      Real.log (dist w z) + Real.log ‖remove r z f w‖ - Real.log (10*r) := by
  have eq := equation (r := r) hz w
  rw [abs_of_pos (by positivity)] at eq
  have yes : 0 < ‖f w‖ := pos_of_mul_pos_right (eq ▸ mul_pos away live : 0 < 10*r*‖f w‖)
    (by positivity)
  have logs := congrArg Real.log eq
  rw [Real.log_mul away.ne' live.ne',Real.log_mul (by positivity) yes.ne'] at logs
  exact ⟨yes,by linarith only [logs]⟩

end DistinctPressure.PacketGain.Localization
