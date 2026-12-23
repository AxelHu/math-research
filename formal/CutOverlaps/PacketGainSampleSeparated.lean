import CutOverlaps.PacketGainSampleSingles

/-! The dimension formula in the exponentially separated case.
No auxiliary packet construction or entropy hypotheses remain. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
namespace DistinctPressure.PacketGain
open Cells Components TestGeometry Pressure Pressure.Interval
open CutOverlaps.History.Cylinder
open scoped Pointwise

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m k c a : ℕ} {B : Type}

open Filter
namespace Stage

open Pressure.Covers Topology Defect
open scoped ENNReal
variable {E : ℕ} {f g : σ}
    (analytic : ∀ i, AnalyticOnNhd ℝ (G.map i) unitInterval)
    (moves : ¬ ∃ x ∈ unitInterval, ∀ i, G.map i x = x)
    (np : ¬ CutOverlaps.History.Markers.Projective G.map) (sep : Separated G E)
    (geom : (dimH K).toReal < 1 → Geometry G K f g)

include analytic moves np sep geom

theorem separated_branch (h : Invariant G K) : Branches G K analytic h := by
  intro small law
  exact Or.inl (singles analytic h law (geom small) moves np sep)

theorem separated_dimensions (compact : IsCompact K) (live : K.Nonempty)
    (hinv : ∀ z : unitInterval, z ∈ K ↔ ∃ i, ∃ x ∈ K, G.restrict i x = z) :
    ∃! s : ℝ, 0 ≤ s ∧ ZeroPressure G s ∧
      let A := (Subtype.val : unitInterval → ℝ) '' K
      let d := ENNReal.ofReal (min 1 s)
      (dimH A = d ∧ packing A = d ∧ lowerBox A = d ∧ upperBox A = d) ∧
        Tendsto (quotient A) (𝓝[>] 0) (𝓝 (min 1 s)) :=
  slot_dimensions G K analytic compact live hinv (separated_branch analytic moves np sep geom _)

end Stage
end DistinctPressure.PacketGain
