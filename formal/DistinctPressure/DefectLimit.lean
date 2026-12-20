import DistinctPressure.DefectAllDimensions
import DistinctPressure.PressureBoxLimit

/-! A single entry point with both ordinary limits, the unique root
and the dimension equalities. -/

noncomputable section
namespace DistinctPressure.Defect
open Pressure Pressure.Interval Pressure.Covers Filter
open scoped ENNReal Topology

variable {σ ι : Type*} [Fintype σ] [Nonempty σ] [Nonempty ι]
  (G : Generators σ) (K : Set unitInterval) {pack : ι → Packet}

/-- The covering ratio converges as real positive radii decrease to zero. -/
theorem covering_limit_of_packet_inputs
    (hinv : ∀ z : unitInterval, z ∈ K ↔ ∃ i, ∃ x ∈ K, G.restrict i x = z)
    (hne : K.Nonempty) {s : ℝ} (hs : 0 ≤ s) (hz : ZeroPressure G s)
    (htest : PacketInputs G K pack) :
    Tendsto (quotient ((Subtype.val : unitInterval → ℝ) '' K)) (𝓝[>] 0) (𝓝 (min 1 s)) := by
  obtain ⟨_, _, hl, hu⟩ := all_dimensions_of_packet_inputs G K hinv hne hs hz htest
  exact quotient_limit (hne.image _) (le_min zero_le_one hs) hl.ge hu.le

/-- All statements are about the distinct products of the given maps
and the invariant subset of the real line. The remaining analytic input
is stated separately as PacketInputs. -/
theorem pressure_dimension
    (hinv : ∀ z : unitInterval, z ∈ K ↔ ∃ i, ∃ x ∈ K, G.restrict i x = z)
    (hne : K.Nonempty) (htest : PacketInputs G K pack) :
    ∃! s : ℝ, 0 ≤ s ∧ ZeroPressure G s ∧
      let A := (Subtype.val : unitInterval → ℝ) '' K
      let d := ENNReal.ofReal (min 1 s)
      (dimH A = d ∧ packing A = d ∧ lowerBox A = d ∧ upperBox A = d) ∧
        Tendsto (quotient A) (𝓝[>] 0) (𝓝 (min 1 s)) := by
  obtain ⟨s, ⟨hs, hz⟩, hu⟩ := unique_zero G
  refine ⟨s, ⟨hs, hz, all_dimensions_of_packet_inputs G K hinv hne hs hz htest,
    covering_limit_of_packet_inputs G K hinv hne hs hz htest⟩, ?_⟩
  exact fun t h => hu t ⟨h.1, h.2.1⟩

end DistinctPressure.Defect
