import CutOverlaps.PacketGainSplitLaw
import CutOverlaps.HistoryTrialDimensions

/-! The guarding alternative in the nonprojective real case.
Both exponential separation and the projective exception are
expressed on the original family, before any recoding. -/

noncomputable section
open Set Metric Filter Topology CutOverlaps MobiusOverlaps.Cuts
open CutOverlaps.Components CutOverlaps.Phase
open HolomorphicOverlaps AnalyticOverlaps.Field
open scoped Classical Pointwise
namespace DistinctPressure.PacketGain.Guarding
open Pressure Pressure.Interval

variable {σ : Type*} [Fintype σ] [Nonempty σ] {G : Generators σ}
    {φ : σ → ℂ → ℂ} {n : ℕ}

variable {K : Set unitInterval}

theorem guarding (analytic : ∀ i, AnalyticOnNhd ℝ (G.map i) unitInterval)
    (moves : ¬ ∃ x ∈ unitInterval, ∀ j, G.map j x = x)
    (np : ¬ CutOverlaps.History.Markers.Projective G.map)
    (inv : Invariant G K) :
    CutOverlaps.History.Trial.guarding analytic inv := by
  intro crowd
  obtain ⟨r⟩ := atlas analytic moves np crowd
  obtain ⟨z⟩ := r.reserve
  exact ⟨z.S,z.factor,z.positive,z.decay,z.guards analytic inv⟩

end DistinctPressure.PacketGain.Guarding
