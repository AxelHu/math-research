import CutOverlaps.PacketGainListError

/-! The only false-proposal estimate left on a coarse cell is a
deterministic list of possible derivative bins. The candidate and
the test band are chosen after the common screen is fixed. -/

noncomputable section
open Set MeasureTheory CutOverlaps
namespace DistinctPressure.PacketGain.Probe
open Cells Decision Angles Components

variable {Ω Γ Y I : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ] [MeasurableSpace Y]
    {μ : Measure Ω} {γ : Measure Γ}
    {ν : Measure Y} {β δ ρ : ℝ}
    {P V O H F : Cells Ω} {R : Set Ω} {code : Ω → I} {x : I → ℝ}

variable [Fintype I] (s : Sampling μ P γ ν β)

structure LocalTest (s : Sampling μ P γ ν β) (V O : Cells Ω) (R : Set Ω)
    (code : Ω → I) (x : I → ℝ) (δ : ℝ) where
  lo : ℕ
  hi : ℕ
  order : lo ≤ hi
  narrow : spans x (code '' R) lo
  resolves : ∀ z ∈ R, ∀ y ∈ R, dist (x (code z)) (x (code y)) ≤ tolerance hi →
    y ∈ V.atPoint z
  f : I → Γ → Y → ℝ
  meas : ∀ i g, Measurable (f i g)
  ρ : ℝ
  read : s.agrees O R code f ρ
  lists : ∀ k : ℕ, lo ≤ k → k < hi → ∀ i ∈ code '' R,
    ∃ T : Set (Γ × Y), MeasurableSet T ∧ (∀ g, 1-β/2 ≤ ν.real (rows T g)) ∧
      ∀ j ∈ code '' R, mesh I k < dist (x i) (x j) → dist (x i) (x j) ≤ tolerance k →
        s.screen.compatible (possible (f j) (f i) ρ T) (δ/Fintype.card I)

variable [IsFiniteMeasure μ] [IsProbabilityMeasure γ] [IsProbabilityMeasure ν]
    [Fintype Γ] [MeasurableSingletonClass Γ] {s : Sampling μ P γ ν β}

def LocalTest.layout (l : LocalTest s V O R code x δ) (stable : Stable P R)
    (known : Indexing P code) (pos : 0 ≤ β) (floor : 0 ≤ δ) :
    Layout μ P V (O.pair s.bit) R code x β δ where
  known := known
  lo := l.lo
  hi := l.hi
  order := l.order
  narrow := l.narrow
  resolves := l.resolves
  probes := by
    intro k low high i hi
    obtain ⟨T,mT,large,wrong⟩ := l.lists k low high i hi
    refine ⟨s.accept O R code i T,s.accept_meas O R code i T,
      s.readable O R code i T,s.true_mass O R code i T stable known pos mT large,?_⟩
    intro z inside gap near
    exact s.false_mass O R code l.f stable known l.read l.meas i T z inside
      (div_nonneg floor (Nat.cast_nonneg _)) (wrong _ (mem_image_of_mem _ inside) gap near)

end DistinctPressure.PacketGain.Probe
