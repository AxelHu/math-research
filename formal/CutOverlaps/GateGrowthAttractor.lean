import CutOverlaps.GateGrowthReal
import CutOverlaps.PacketGainSplitFinal

noncomputable section
open Set MeasureTheory Filter
open scoped Classical
namespace CutOverlaps.GateGrowth
open Cells Phase GroupGain DistinctPressure.PacketGain.Clock

open DistinctPressure DistinctPressure.PacketGain Pressure Pressure.Interval History
open MobiusOverlaps.Cuts
variable {σ : Type*} [Fintype σ] [Nonempty σ] {G : Generators σ}
    {J c : ℕ} {η δ ε : ℝ}

open Pressure.Covers Defect Topology
open scoped ENNReal

/-- The four set dimensions for the nonprojective interval case.
All word, auxiliary-law, observation and separation estimates are internal. -/
theorem nonprojective {K : Set unitInterval}
    (analytic : ∀ i, AnalyticOnNhd ℝ (G.map i) unitInterval)
    (moves : ¬ ∃ x ∈ unitInterval, ∀ i, G.map i x = x)
    (np : ¬ Markers.Projective G.map)
    (compact : IsCompact K) (live : K.Nonempty)
    (eq : ∀ z : unitInterval, z ∈ K ↔ ∃ i, ∃ x ∈ K, G.restrict i x = z) :
    ∃! s : ℝ, 0 ≤ s ∧ ZeroPressure G s ∧
      let A := (Subtype.val : unitInterval → ℝ) '' K
      let d := ENNReal.ofReal (min 1 s)
      (dimH A = d ∧ packing A = d ∧ lowerBox A = d ∧ upperBox A = d) ∧
        Tendsto (quotient A) (𝓝[>] 0) (𝓝 (min 1 s)) :=
  Trial.dimensions analytic moves np compact live (gate analytic moves np live (Tail.preimages eq))
    eq (Guarding.guarding analytic moves np (invariant_of_equation eq))

end CutOverlaps.GateGrowth
