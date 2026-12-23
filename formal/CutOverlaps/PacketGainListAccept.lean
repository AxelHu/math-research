import CutOverlaps.PacketGainListSampling

/-! A proposal is accepted if it has any representative with
the given observation whose tail belongs to the prescribed list.
This is a finite union of observation cells even for infinite tails. -/

noncomputable section
open Set MeasureTheory CutOverlaps
namespace DistinctPressure.PacketGain.Probe
open Cells Decision Angles Components

variable {Ω Γ Y I : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ] [MeasurableSpace Y]
    {μ : Measure Ω} {γ : Measure Γ}
    {ν : Measure Y} {β δ ρ : ℝ}
    {P V O H F : Cells Ω} {R : Set Ω} {code : Ω → I} {x : I → ℝ}

namespace Sampling
variable (s : Sampling μ P γ ν β) (O : Cells Ω) (R : Set Ω) (code : Ω → I)
    (i : I) (T : Set (Γ × Y))

def hit := {z | ∃ w ∈ O.atPoint z, w ∈ R ∧ code w = i ∧ s.sample w ∈ T}

theorem hit_stable {z w : Ω} (same : w ∈ O.atPoint z) :
    z ∈ s.hit O R code i T ↔ w ∈ s.hit O R code i T := by
  unfold hit
  simp only [mem_setOf_eq,O.stable same]

theorem hit_meas : MeasurableSet (s.hit O R code i T) :=
  cells_measurable O (fun _ hz _ same => (s.hit_stable O R code i T same).mp hz)

def accept := s.hit O R code i T \ s.flagged

theorem accept_meas : MeasurableSet (s.accept O R code i T) :=
  (s.hit_meas O R code i T).diff s.measurable_flag

theorem readable :
    (O.pair s.bit).refines (Cells.flag (s.accept O R code i T) (s.accept_meas O R code i T)) := by
  apply (flag_iff _).mpr
  intro z w same
  have bit := (flag_iff s.measurable_flag).mp (snd O s.bit) z w same
  exact and_congr (s.hit_stable O R code i T same.1) (not_congr bit)

variable [IsFiniteMeasure μ] [IsProbabilityMeasure γ] [IsProbabilityMeasure ν]

theorem true_mass (stable : Stable P R) (known : Indexing P code)
    (positive : 0 ≤ β) (meas : MeasurableSet T) (large : ∀ g, 1-β/2 ≤ ν.real (rows T g))
    (z : Ω) (inside : z ∈ R) (right : code z = i) :
    (1-β) * μ.real (P.atPoint z) ≤ μ.real (s.accept O R code i T ∩ P.atPoint z) := by
  have good := mul_le_mul_of_nonneg_right (s.correct positive meas large)
    (show 0 ≤ μ.real (P.atPoint z) from measureReal_nonneg)
  rw [← s.law z _ (meas.diff s.measurable_mark)] at good
  refine good.trans (measureReal_mono ?_)
  rintro w ⟨⟨yes,light⟩,same⟩
  exact ⟨⟨⟨w,O.mem w,stable z inside same,(known z w same).trans right,yes⟩,light⟩,same⟩

end Sampling
end DistinctPressure.PacketGain.Probe
