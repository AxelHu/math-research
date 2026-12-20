import QuarterSlices.Data

/-! Exact finite arithmetic for the angular majorant, without a native evaluator. -/

namespace QuarterSlices

set_option maxHeartbeats 7500000
set_option maxRecDepth 32768

theorem accepted : chart.ok left right = true := by decide +kernel

theorem sizes : chart.size = 232 ∧ chart.low = 15707963042 ∧
    chart.high = 3923980509433698789 := by decide +kernel

theorem strict : 1000000 * chart.high < 249809 * 1000000000 * chart.low := by
  rw [sizes.2.1, sizes.2.2]
  decide

end QuarterSlices
