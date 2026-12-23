import CutOverlaps.PlaceSelectLensScreen

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}

namespace Lens
open DistinctPressure DistinctPressure.PacketGain Probe
open Cells Decision Angles

variable {Γ Y X : Type*} [MeasurableSpace Γ] [MeasurableSpace Y] [Fintype Γ]
    [MeasurableSingletonClass Γ] [Fintype X] [Nonempty X]
    {γ : Measure Γ} {ν : Measure Y} {tail : Y → ℂ} {N T B b c : ℕ}
    {β ε θ C L δ : ℝ} {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    [Fintype A] (d : Disks.Ground F K D I V i r)
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ : Measure Ω₀} {code : Ω₀ → X} {R : Set Ω₀}
    {W H O Q Z : Cells Ω₀} {s : Probe.Sampling μ (W.pair H) γ ν β}
    {q : Gate φ I s.screen.label N T C}


variable {label : Cells Γ} (a : Precision D ε θ)
    (g : Gate φ I label N T C) (ready : Lens.Budget d a C L N T B (Fintype.card X))
    (pc : 0 < C) (inside : ∀ y, tail y ∈ I) (meas : Measurable tail)
    (rich : ∀ y, (D-a.η)*N ≤ entropy γ univ (polar D N (g.read tail y)) label)
    (fresh : Probe.Fresh μ (W.pair H) γ ν)

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure γ] [IsProbabilityMeasure ν]
    {E : Set Ω₀}

/-- One observation. The fine label can depend on both the coarse data
and the candidate. The error is six bits independently of the depth. -/
theorem observe (nn : 0 ≤ L) (lists : Tails ν tail N B a.β)
    (known : Indexing W code) (given : W.refines Z) (decide : Determines Z Q code)
    (read : O.refines H) (marked : MeasurableSet E) (rare : μ.real E ≤ 1/(Fintype.card X:ℝ))
    (sites : ∀ R ∈ (Z.pair H).parts, R ⊆ E ∨
      Nonempty (Site (prepare d a g ready pc inside meas rich fresh) g tail Q O R code L)) :
    (1-ε) * entropy μ univ Q Z ≤ cmi μ W O Z + 6 := by
  obtain ⟨b,c,size,price,limit⟩ := ready.boxes
  refine observed (prepare d a g ready pc inside meas rich fresh)
    a.loss known given decide read marked rare ?_
  intro R cell
  rcases sites R cell with bad|site
  · exact Or.inl bad
  exact Or.inr ⟨_,⟨site.some.test d ready.positive pc nn inside meas lists
    (fun _ => rfl) size price limit⟩⟩

end Lens

end CutOverlaps.History.Sets
