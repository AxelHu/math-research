import CutOverlaps.HistoryTrialResult
import CutOverlaps.HistoryTrialPositive
import CutOverlaps.PacketGainSampleSeparated

/-! Both statistical branches have been reduced to the gate theorem
and (only if exponential separation fails) one uniform guarding law. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts DistinctPressure
open DistinctPressure.PacketGain Pressure Pressure.Interval
open scoped Classical
namespace CutOverlaps.History.Trial
open Cells Phase Tail Assembly
variable {σ : Type*} [Fintype σ] [Nonempty σ] {G : Generators σ} {K : Set unitInterval}
    {A B J₀ n m : ℕ} {ε ζ κ : ℝ} {D : Distortion.Data G.map Line.segment}

open Pressure.Covers Defect
open scoped ENNReal

variable (analytic : ∀ i, AnalyticOnNhd ℝ (G.map i) unitInterval)
    (moves : ¬ ∃ x ∈ unitInterval, ∀ i, G.map i x = x)
    (np : ¬ Markers.Projective G.map)
    (compact : IsCompact K) (live : K.Nonempty)
    (gain : Gate.Available G)

def guarding (inv : Invariant G K) : Prop :=
  (¬ ∃ E, Cylinder.Separated G E) → ∃ (S : SlotLaw G) (κ : ℝ),
    0 ≤ κ ∧ κ < 1 ∧ S.Guards analytic inv κ

include moves np compact live gain

theorem branches (pre : G.family.system.Preimages K) (inv : Invariant G K)
    (guard : guarding analytic inv) : Branches G K analytic inv := by
  by_cases sep : ∃ E, Cylinder.Separated G E
  · obtain ⟨E,h⟩ := sep
    let f := Classical.arbitrary σ
    obtain ⟨g,diff⟩ := Stage.different G f moves
    exact Stage.separated_branch analytic moves np h
      (Clock.geometry analytic diff compact live) inv
  obtain ⟨S,κ,nonneg,small,guards⟩ := guard sep
  have hd := positive analytic moves compact live pre inv
  intro thin valid
  refine Or.inr ⟨S,κ,nonneg,small,Eventually.frequently ?_⟩
  exact Eventually.of_forall fun _ hb =>
    trials analytic moves np compact live pre inv hd thin valid gain guards hb

theorem dimensions
    (eq : ∀ z : unitInterval, z ∈ K ↔ ∃ i, ∃ x ∈ K, G.restrict i x = z)
    (guard : guarding analytic (invariant_of_equation eq)) :
    ∃! s : ℝ, 0 ≤ s ∧ ZeroPressure G s ∧
      let A := (Subtype.val : unitInterval → ℝ) '' K
      let d := ENNReal.ofReal (min 1 s)
      (dimH A = d ∧ packing A = d ∧ lowerBox A = d ∧ upperBox A = d) ∧
        Tendsto (quotient A) (𝓝[>] 0) (𝓝 (min 1 s)) :=
  slot_dimensions G K analytic compact live eq
    (branches analytic moves np compact live gain (Tail.preimages eq)
      (invariant_of_equation eq) guard)

end CutOverlaps.History.Trial
