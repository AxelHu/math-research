import CutOverlaps.PacketGainTuneCap
import CutOverlaps.PacketGainTuneRates
import CutOverlaps.DyadicScales

noncomputable section
open Set Metric CutOverlaps MeasureTheory
namespace DistinctPressure.PacketGain.Localization
open Components Phase Filter

variable {r x y T A p : ℝ} {k l v j n : ℕ} {C : Charts r}
    {I : Type*} [Fintype I]

variable {i J V : ℕ}

theorem linear (u w : ℝ) :
    ∀ᶠ n : ℕ in atTop, u + w*n ≤ (n:ℝ)*n := by
  filter_upwards [eventually_ge_atTop 1,(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (|u| + w))] with n big h
  have le := mul_le_mul_of_nonneg_right h (Nat.cast_nonneg n)
  have e : (1:ℝ) ≤ n := by exact_mod_cast big
  linarith only [le,(le_abs_self u).trans (le_mul_of_one_le_right (abs_nonneg u) e)]

theorem small_period (hr : 0 < r) (pos : 0 < V) :
    ∀ᶠ n : ℕ in atTop, period (V*n) ≤ r/2 := by
  filter_upwards [CutOverlaps.Ball.periods_zero.eventually
    (gt_mem_nhds (show 0 < r/2 by positivity))] with n h
  exact (tolerance_anti (Nat.cast_le.mpr (Nat.le_mul_of_pos_left n pos))).trans h.le

def Charts.width (C : Charts r) (J : ℕ) := C.overhead + 32^(J+1)

theorem Charts.width_le (C : Charts r) (hn : 0 < n) (hi : i ≤ J) :
    C.overhead + ⌈Defect.resolution n i/4⌉₊ ≤ C.width J*n := by
  rw [width,add_mul]
  refine Nat.add_le_add (Nat.le_mul_of_pos_right _ hn) (Nat.ceil_le.mpr ?_)
  rw [Defect.resolution,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 32) (Nat.add_le_add_right hi 1))
    (Nat.cast_nonneg _))
  exact div_le_self (by positivity) (by norm_num)

end DistinctPressure.PacketGain.Localization
