import CutOverlaps.HistoryRoutePrice

/-! Null record values can be omitted from a conditional prediction
without any loss in entropy. -/

noncomputable section
open Set MeasureTheory
open scoped Classical
namespace CutOverlaps.History.Route
open Cells

variable {Ω X : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {B : Set Ω} {Y P : Cells Ω}
variable {E J : Type*} {s : ℕ}

omit [IsFiniteMeasure μ] in
theorem live_entropy (h : ∀ᵐ w ∂μ, w ∈ B) (Y P : Cells Ω) :
    entropy μ B Y P = entropy μ univ Y P := by
  have eq : B =ᵐ[μ] (univ : Set Ω) := by
    filter_upwards [h] with x hx
    exact propext ⟨fun _ => mem_univ x,fun _ => hx⟩
  have cost (V : Cells Ω) : pointCost μ B V = pointCost μ univ V := by
    funext x
    have sub : (B ∩ V.atPoint x : Set Ω) =ᵐ[μ] (univ ∩ V.atPoint x : Set Ω) := by
      filter_upwards [h] with y hy
      exact propext ⟨fun t => ⟨mem_univ y,t.2⟩,fun t => ⟨hy,t.2⟩⟩
    unfold pointCost
    rw [measureReal_def,measureReal_def,measure_congr sub]
  rw [entropy,entropy,Measure.restrict_congr_set eq]
  simp only [score,cost]

end CutOverlaps.History.Route
