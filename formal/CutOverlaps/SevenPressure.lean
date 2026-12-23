import CutOverlaps.SevenWeights
import CutOverlaps.HistorySetsUpper

noncomputable section
open Set Filter Topology MeasureTheory RealMultipliers MobiusOverlaps.Cuts
open scoped Classical Pointwise
namespace CutOverlaps.Seven
open History.Sets

variable {A : Type*} [Fintype A] [Nonempty A]

def value (r : ℕ) : ℝ := Real.log r / Real.log 3

theorem three_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)

theorem log_nonneg (r : ℕ) (hr : 0 < r) : 0 ≤ value r :=
  div_nonneg (Real.log_nonneg (by exact_mod_cast hr)) three_pos.le

theorem pressure_eq (ι : A → Letters) {F : OpenFamily disc (fun i => f (ι i))}
    (c : Core F carpet) (free : Free disc (fun i => f (ι i))) :
    pressure carpet F (value (Fintype.card A)) = 0 := by
  have hp : 0 < (Fintype.card A : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  apply tendsto_nhds_unique (c.limit (log_nonneg _ Fintype.card_pos))
  apply tendsto_const_nhds.congr'
  filter_upwards with n
  rw [partition ι c free,DistinctPressure.Pressure.bits,Real.log_mul (pow_pos hp n).ne'
    (Real.rpow_pos_of_pos (by positivity) _).ne',Real.log_rpow (by positivity),Real.log_inv,
    Real.log_pow,Real.log_pow,value]
  have e : (n:ℝ) * Real.log (Fintype.card A) +
      Real.log (Fintype.card A) / Real.log 3 * -(n * Real.log 3) = 0 := by
    field_simp [three_pos.ne']
    ring
  rw [e,zero_div,zero_div]

theorem grid_count : Fintype.card Grid = 6 := by simp [Grid]
theorem total_count : Fintype.card Letters = 7 := by simp [Letters]

theorem small_zero : pressure carpet grid (value 6) = 0 := by
  simpa only [grid_count] using pressure_eq some small_core small_free

theorem large_zero : pressure carpet full (value 7) = 0 := by
  simpa only [total_count] using pressure_eq id large_core large_free

theorem gap : value 6 < value 7 := by
  unfold value
  exact (div_lt_div_iff_of_pos_right three_pos).mpr (Real.log_lt_log (by norm_num) (by norm_num))

theorem split : value 6 = 1 + Real.log 2 / Real.log 3 := by
  have e : (6:ℝ) = 3 * 2 := by norm_num
  norm_num [value]
  rw [e,Real.log_mul (by norm_num) (by norm_num),add_div,div_self three_pos.ne']

end CutOverlaps.Seven
