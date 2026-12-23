import CutOverlaps.PacketGainListAccept

/-! Strict slack in the observation radius makes the set of
compatible values open. No projection measurability assumption
on an uncountable list of possible witnesses is needed. -/

noncomputable section
open Set MeasureTheory CutOverlaps
namespace DistinctPressure.PacketGain.Probe
open Cells Decision Angles Components

variable {Ω Γ Y I : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ] [MeasurableSpace Y]
    {μ : Measure Ω} {γ : Measure Γ}
    {ν : Measure Y} {β δ ρ : ℝ}
    {P V O H F : Cells Ω} {R : Set Ω} {code : Ω → I} {x : I → ℝ}

def possible (f h : Γ → Y → ℝ) (ρ : ℝ) (T : Set (Γ × Y)) : Set (Γ × Y) :=
  {p | ∃ y ∈ rows T p.1, dist (f p.1 p.2) (h p.1 y) < ρ}

theorem possible_meas [Fintype Γ] [MeasurableSingletonClass Γ]
    {f : Γ → Y → ℝ} (mf : ∀ g, Measurable (f g)) (h : Γ → Y → ℝ) (T : Set (Γ × Y)) :
    MeasurableSet (possible f h ρ T) := by
  let D := fun g => ⋃ y ∈ rows T g, Metric.ball (h g y) ρ
  have openD : ∀ g, IsOpen (D g) :=
    fun _ => isOpen_iUnion fun _ => isOpen_iUnion fun _ => Metric.isOpen_ball
  have eq : possible f h ρ T = ⋃ g, ({g} : Set Γ) ×ˢ (f g ⁻¹' D g) := by
    ext ⟨g,y⟩
    simp [D,possible,Metric.mem_ball]
  rw [eq]
  exact MeasurableSet.iUnion fun g =>
    (measurableSet_singleton _).prod (mf g (openD g).measurableSet)

namespace Sampling
variable (s : Sampling μ P γ ν β) (O : Cells Ω) (R : Set Ω) (code : Ω → I)
    (f : I → Γ → Y → ℝ)

def agrees (ρ : ℝ) : Prop :=
  ∀ z ∈ R, ∀ w ∈ R, w ∈ O.atPoint z →
    (s.sample w).1 = (s.sample z).1 ∧
    dist (f (code z) (s.sample z).1 (s.sample z).2)
      (f (code w) (s.sample w).1 (s.sample w).2) < ρ

variable [IsFiniteMeasure μ] [IsProbabilityMeasure γ] [IsProbabilityMeasure ν]
    [Fintype Γ] [MeasurableSingletonClass Γ]

theorem false_mass (stable : Stable P R) (known : Indexing P code)
    (read : s.agrees O R code f ρ) (meas : ∀ i g, Measurable (f i g))
    (i : I) (T : Set (Γ × Y)) (z : Ω) (inside : z ∈ R)
    {ε : ℝ} (nn : 0 ≤ ε)
    (lists : s.screen.compatible (possible (f (code z)) (f i) ρ T) ε) :
    μ.real (s.accept O R code i T ∩ P.atPoint z) ≤ ε * μ.real (P.atPoint z) := by
  have low := s.screen.false_mass (ν := ν) nn s.measurable_mark
    (possible_meas (meas (code z)) (f i) T) lists
  have cost := mul_le_mul_of_nonneg_right low
    (show 0 ≤ μ.real (P.atPoint z) from measureReal_nonneg)
  rw [← s.law z _ ((possible_meas (meas (code z)) (f i) T).diff s.measurable_mark)] at cost
  refine (measureReal_mono ?_).trans cost
  rintro u ⟨⟨⟨w,link,live,proposed,tail⟩,light⟩,same⟩
  obtain ⟨first,close⟩ := read u (stable z inside same) w live link
  refine ⟨⟨⟨(s.sample w).2,?_,?_⟩,light⟩,same⟩
  · rw [← first]
    exact tail
  rw [known z u same,proposed,first] at close
  exact close

end Sampling
end DistinctPressure.PacketGain.Probe
