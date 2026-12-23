import CutOverlaps.PlaceSelectLensPossible

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}

namespace Lens
open DistinctPressure DistinctPressure.PacketGain Probe
open Cells Decision Angles

variable {Ω₀ Γ Y X : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Γ] [MeasurableSpace Y]
    {μ : Measure Ω₀} {γ : Measure Γ} {ν : Measure Y} {β δ ρ ε : ℝ}
    {P V₀ O H₀ F₀ : Cells Ω₀} {R : Set Ω₀} {code : Ω₀ → X} {x : X → ℂ}

variable [Fintype X]

structure Trial (s : Probe.Sampling μ P γ ν β) (V₀ O : Cells Ω₀) (R : Set Ω₀)
    (code : Ω₀ → X) (x : X → ℂ) (δ : ℝ) where
  lo : ℕ
  hi : ℕ
  order : lo ≤ hi
  narrow : spans x (code '' R) lo
  resolves : ∀ z ∈ R, ∀ y ∈ R, dist (x (code z)) (x (code y)) ≤ tolerance hi →
    y ∈ V₀.atPoint z
  f : X → Γ → Y → ℂ
  meas : ∀ i g, Measurable (f i g)
  ρ : ℝ
  read : Reports s O R code f ρ
  lists : ∀ k : ℕ, lo ≤ k → k < hi → ∀ i ∈ code '' R,
    ∃ T : Set (Γ × Y), MeasurableSet T ∧ (∀ g, 1-β/2 ≤ ν.real (rows T g)) ∧
      ∀ j ∈ code '' R, mesh X k < dist (x i) (x j) → dist (x i) (x j) ≤ tolerance k →
        s.screen.compatible (fits (f j) (f i) ρ T) (δ/Fintype.card X)

variable [IsFiniteMeasure μ] [IsProbabilityMeasure γ] [IsProbabilityMeasure ν]
    [Fintype Γ] [MeasurableSingletonClass Γ] {s : Probe.Sampling μ P γ ν β}

def Trial.layout (l : Trial s V₀ O R code x δ) (stable : Stable P R)
    (known : Indexing P code) (pos : 0 ≤ β) (floor : 0 ≤ δ) :
    Probe.Layout μ P V₀ (O.pair s.bit) R code x β δ where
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
    exact false_mass s O R code l.f stable known l.read l.meas i T z inside
      (div_nonneg floor (Nat.cast_nonneg _)) (wrong _ (mem_image_of_mem _ inside) gap near)

variable [Nonempty X] {W : Cells Ω₀} {E : Set Ω₀}

omit [IsFiniteMeasure μ] in
/-- The split tree works on complex coordinates directly. -/
theorem observed [IsProbabilityMeasure μ] (s : Probe.Sampling μ (W.pair H₀) γ ν β)
    (small : ∀ n : ℝ, 1 ≤ n → Probe.Small β (Probe.allowance n) ε)
    (known : Indexing W code) (given : W.refines F₀)
    (label : Determines F₀ V₀ code) (read : O.refines H₀)
    (meas : MeasurableSet E) (rare : μ.real E ≤ 1/(Fintype.card X:ℝ))
    (tests : ∀ D ∈ (F₀.pair H₀).parts, D ⊆ E ∨
      ∃ x : X → ℂ, Nonempty (Trial s V₀ O D code x (Probe.allowance (Fintype.card X)))) :
    (1-ε) * entropy μ univ V₀ F₀ ≤ cmi μ W O F₀ + 6 := by
  have num : (1:ℝ) ≤ Fintype.card X := by exact_mod_cast Fintype.card_pos
  refine (all_test (M := ℂ) (small _ num) given known label read s.size meas ?_).trans
    (add_le_add le_rfl (uniform_price num rare))
  intro D cell
  rcases tests D cell with bad|⟨coord,⟨test⟩⟩
  · exact Or.inl bad
  have ref : (W.pair H₀).refines (F₀.pair H₀) :=
    ((fst _ _).trans given).pair (snd _ _)
  have stable : Stable (W.pair H₀) D := by
    intro z hz
    rw [← (F₀.pair H₀).eq_of_mem cell hz]
    exact ref z
  have index : Indexing (W.pair H₀) code := fun u v same => known u v same.1
  exact Or.inr ⟨coord,⟨test.layout stable index (small _ num).pos.le (allowance_pos num).le⟩⟩

end Lens

end CutOverlaps.History.Sets
