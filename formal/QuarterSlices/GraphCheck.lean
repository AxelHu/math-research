import QuarterSlices.GraphData

/-! Exact graph witnesses on the original signed chart. -/

namespace QuarterSlices.Graph

open SliceOscillations.Certified

set_option maxRecDepth 32768
set_option maxHeartbeats 6500000

theorem verified : good scores Data.chart = true := by decide +kernel

theorem checked :
    legal start follow = true ∧ follow.length = 83 ∧
    finish start follow = start ∧ cost start follow = P := by decide +kernel

theorem cycle : Walk start 83 start P := by
  have h := realizes checked.1
  rw [checked.2.1,checked.2.2.1,checked.2.2.2] at h
  exact h

theorem ratio :
    4000000^83 * P < 14999985^83 := by decide +kernel

end QuarterSlices.Graph
