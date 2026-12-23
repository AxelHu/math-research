import CutOverlaps.PacketGainFullReport

/-! Uniform guard placement requirement, stated entirely in
terms of the original word lengths. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps Filter
namespace DistinctPressure.PacketGain
open Cells Phase Components TestGeometry Pressure Pressure.Interval
open scoped Pointwise

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ}

def SlotLaw.Guards (S : SlotLaw G)
    (analytic : ∀ i, AnalyticOnNhd ℝ (G.map i) unitInterval)
    (h : Invariant G K) (κ : ℝ) : Prop :=
  ∀ R : ℕ, ∀ ζ : ℝ, 0 < ζ → ∀ᶠ n : ℕ in atTop,
    ∀ {m : ℕ} {o : Source K} {w : LipEnd unitInterval → ℝ}
      (s : ThreeSegment G) (r : Original G o) (law : G.family.system.Target n w)
      (hn : 0 < n) (hm : 0 < m) (t : SlotLaw.Template S o r),
      s.suffix.length ≤ n →
      (∀ i, ((s.original r analytic h law hn hm).piece i).length ≤ R*n) →
      s.Guarded r analytic h law hn hm t κ ζ

end DistinctPressure.PacketGain
