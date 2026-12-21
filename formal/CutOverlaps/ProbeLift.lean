import CutOverlaps.PointTests
import CutOverlaps.AddNoise

/-! Lifting a test on the original sample to a product without
using its auxiliary coordinate. Measurability, visibility and
all unnormalized atom bounds are preserved. -/

noncomputable section
open Set MeasureTheory
namespace CutOverlaps.Decision
open Components

variable {Ω I M S : Type*} [MeasurableSpace Ω] [Fintype I] [PseudoMetricSpace M]
    [MeasurableSpace S] {P O : Cells Ω} {Q : Measure Ω}
    {U : Set Ω} {code : Ω → I} {x : I → M} {k : ℕ} {β γ : ℝ}

theorem AtBand.fst (t : AtBand Q P O U code x k β γ) (σ : Measure S) [IsProbabilityMeasure σ] :
    AtBand (Q.prod σ) (P.read measurable_fst) (O.read measurable_fst)
      (Prod.fst ⁻¹' U) (code ∘ Prod.fst) x k β γ := by
  intro i hi
  have live : i ∈ code '' U := by
    obtain ⟨z,hz,rfl⟩ := hi
    exact ⟨z.1,hz,rfl⟩
  obtain ⟨r⟩ := t i live
  refine ⟨{
    E := Prod.fst ⁻¹' r.E
    measurable := measurable_fst r.measurable
    read := ?_
    correct := ?_
    incorrect := ?_ }⟩
  · apply (flag_iff _).mpr
    intro u v h
    exact (flag_iff _).mp r.read u.1 v.1 h
  · intro z hz eq
    have a := r.correct z.1 hz eq
    rw [←Grid.marginal σ Q (P.atPoint z.1),
      ←Grid.marginal σ Q (r.E ∩ P.atPoint z.1)] at a
    exact a
  intro z hz lo hi
  have b := r.incorrect z.1 hz lo hi
  rw [←Grid.marginal σ Q (P.atPoint z.1),
    ←Grid.marginal σ Q (r.E ∩ P.atPoint z.1)] at b
  exact b

end CutOverlaps.Decision
