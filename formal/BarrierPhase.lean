import BarrierPhase.LinearBarrier
import BarrierPhase.Twins
import BarrierPhase.Selection
import BarrierPhase.ThreeWidths

/-!
# Linear survival and phase comparisons for a branching random walk

The principal theorems are BarrierPhase.Family.linear_barrier and
BarrierPhase.Family.linear_log_error. They concern the actual
infinite-ray event for any finite joint law of finite families.
The namespace BarrierPhase.Twins gives an example with fully
correlated siblings and a positive probability of no children.

The phase modules verify the deterministic family inequalities and
sensitivity comparisons used in Sections 8 and 9.
-/
