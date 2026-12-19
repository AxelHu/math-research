import PeakFlat.DiscreteLogarithmicClock
import Mathlib.Topology.Maps.Proper.Basic

/-! A proper closed log range is discrete. Closedness of the projection
is automatic for the original closed subgroup in a product with compact
rotation coordinate. -/
noncomputable section
namespace PeakFlat.ClosedLogRange
open Set Topology PeakFlat.DiscreteLogarithmicClock
variable {G : Type*} [Group G]

theorem discrete_of_closed_proper_log_range (l : G →* Multiplicative ℝ)
    (hClosed : IsClosed (logRange l : Set ℝ)) (hProper : (logRange l : Set ℝ)≠univ) :
    DiscreteTopology (logRange l) := by
  rcases (logRange l).dense_or_cyclic with hD|⟨a,ha⟩
  · exact (hProper (hClosed.closure_eq.symm.trans hD.closure_eq)).elim
  · rw [ha,←AddSubgroup.zmultiples_eq_closure]
    exact inferInstance

theorem closed_fst_of_compact_rotation {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (H : Set (ℝ×K)) (hH : IsClosed H) : IsClosed (Prod.fst '' H) :=
  isClosedMap_fst_of_compactSpace H hH

#print axioms discrete_of_closed_proper_log_range
end PeakFlat.ClosedLogRange
