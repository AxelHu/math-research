import CutOverlaps.PacketGainProbeRates
import CutOverlaps.AngleFlag

/-! Use a common derivative screen for every test and candidate.
The fresh variables are a finite gate and an independent tail,
conditional on any atom of the candidate and the preceding data. -/

noncomputable section
open Set MeasureTheory CutOverlaps
namespace DistinctPressure.PacketGain.Probe
open Cells Decision Angles Components

variable {Ω Γ Y I : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ] [MeasurableSpace Y]
    {μ : Measure Ω} {γ : Measure Γ}
    {ν : Measure Y} {β δ ρ : ℝ}
    {P V O H F : Cells Ω} {R : Set Ω} {code : Ω → I} {x : I → ℝ}

structure Sampling (μ : Measure Ω) (P : Cells Ω) (γ : Measure Γ)
    (ν : Measure Y) (β : ℝ) where
  sample : Ω → Γ × Y
  measurable : Measurable sample
  law : ∀ z, ∀ E : Set (Γ × Y), MeasurableSet E →
    μ.real (sample ⁻¹' E ∩ P.atPoint z) = (γ.prod ν).real E * μ.real (P.atPoint z)
  screen : Screen γ Y (β/2)
  measurable_mark : MeasurableSet screen.mark

namespace Sampling
variable (s : Sampling μ P γ ν β)

def flagged : Set Ω := s.sample ⁻¹' s.screen.mark

theorem measurable_flag : MeasurableSet s.flagged := s.measurable s.measurable_mark

def bit := Cells.flag s.flagged s.measurable_flag

theorem size : s.bit.parts.card ≤ 2 := flag_size _

variable [IsProbabilityMeasure γ] [IsProbabilityMeasure ν]
theorem correct (positive : 0 ≤ β) {E : Set (Γ × Y)} (meas : MeasurableSet E)
    (large : ∀ g, 1-β/2 ≤ ν.real (rows E g)) :
    1-β ≤ (γ.prod ν).real (E \ s.screen.mark) := by
  have full : 1-β/2 ≤ (γ.prod ν).real E := row_lower meas large
  have rare := s.screen.rare (ν := ν) (by positivity) s.measurable_mark
  have incl : E ⊆ (E \ s.screen.mark) ∪ s.screen.mark := by
    intro z hz
    by_cases h : z ∈ s.screen.mark
    · exact Or.inr h
    exact Or.inl ⟨hz,h⟩
  have bill := (measureReal_mono (μ := γ.prod ν) incl).trans (measureReal_union_le _ _)
  linarith only [bill,full,rare]

end Sampling
end DistinctPressure.PacketGain.Probe
