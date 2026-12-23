import CutOverlaps.PacketGainBlProject
import CutOverlaps.AngleLogs

/-! The dyadic form separates the cost of a lower bound at
the reference point from the cost of logarithmic stability. -/

noncomputable section
open Set Metric CutOverlaps MobiusOverlaps.Cuts
namespace DistinctPressure.PacketGain.Localization
open Components Angles Phase

variable {r ε : ℝ} {k v j : ℕ}
    {x : unitInterval} {F : unitInterval → ℝ}

theorem period_log (j : ℕ) : Real.log (period j) = -(j:ℝ)*Real.log 2 := by
  rw [period,tolerance,Real.log_rpow (by norm_num : (0:ℝ) < 2)]

theorem price_le (hr : 0 < r) (small : 32*r ≤ 1) :
    price r (period v) ≤ (5+v)*Real.log 2 := by
  have h := Real.log_nonpos (by positivity : 0 ≤ 10*r)
    (by linarith only [hr,small])
  rw [price,period_log]
  linarith only [h]

theorem Window.separate (h : Window F x r 4 (period v) k)
    (hr : 0 < r) (small : 32*r ≤ 1) (room : k*(5+v) ≤ j) :
    period j < F x := by
  have live := h.live x (by rw [dist_self]; exact (period_pos _).le)
  have le := h.cost.trans (mul_le_mul_of_nonneg_left (price_le hr small) (Nat.cast_nonneg _))
  have le' : (k:ℝ)*(5+v) ≤ j := by exact_mod_cast room
  have gap := mul_le_mul_of_nonneg_right le' (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))
  rw [←Real.log_lt_log_iff (period_pos _) live,period_log]
  linarith only [gap,le,Real.log_pos (by norm_num : (1:ℝ) < 4)]

theorem speed_le (pos : 0 < ε) (small : ε ≤ r) :
    speed r ε ≤ 12*Real.log 2/ε := by
  have step := div_le_div_of_nonneg_left
    (by positivity : 0 ≤ 10*Real.log 2) pos small
  rw [speed]
  refine (add_le_add_left step _).trans ?_
  rw [←add_div]
  exact div_le_div_of_nonneg_right (by linarith only [log_half]) pos.le

theorem speed_nn (pos : 0 < ε) (small : ε ≤ r) : 0 ≤ speed r ε := by
  have hr := pos.trans_le small
  unfold speed
  positivity

theorem Window.radial_le (h : Window F x r 4 ε k)
    (pos : 0 < ε) (small : ε ≤ r)
    {y z : unitInterval} (hy : dist x y ≤ ε) (hz : dist x z ≤ ε)
    {δ : ℝ} (paid : 12*(k:ℝ) * dist y z ≤ ε * δ) :
    radial (F y) - radial (F z) ≤ δ := by
  have lp := Real.log_pos (by norm_num : (1:ℝ)<2)
  rw [radial,radial,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (h.live y hy),
    abs_of_pos (h.live z hz),←sub_div,div_le_iff₀ lp]
  refine (h.stable y z hy hz).trans ?_
  calc
    _ ≤ k*(12*Real.log 2/ε)*dist y z := by
      gcongr
      exact speed_le pos small
    _ = (12*k*dist y z)*(Real.log 2/ε) := by ring
    _ ≤ (ε*δ)*(Real.log 2/ε) := mul_le_mul_of_nonneg_right paid (by positivity)
    _ = δ*Real.log 2 := by field_simp

end DistinctPressure.PacketGain.Localization
