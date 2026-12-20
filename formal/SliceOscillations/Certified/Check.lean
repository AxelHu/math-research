import SliceOscillations.Certified.Data

/-! Kernel reduction checks the entire table of 310 closed intervals, including
the packed row colourings and all admissible successors. -/

namespace SliceOscillations.Certified.Check

set_option maxHeartbeats 4800000
set_option maxRecDepth 16384

theorem accepted : Tree.Good Data.chart = true := by decide +kernel

end SliceOscillations.Certified.Check
