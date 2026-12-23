import CutOverlaps.CellInfo

/-! Each segment is recovered given the true later records. Chain the
information gains about the records before adding the posterior costs. -/

noncomputable section
open Set MeasureTheory
open scoped Classical
namespace CutOverlaps.History.Route
open Cells

variable {Ω X : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {B : Set Ω} {Y P : Cells Ω}
variable {E J : Type*} {s : ℕ}

theorem tagged (μ : Measure Ω) [IsFiniteMeasure μ] (Y P T : Cells Ω) :
    entropy μ univ Y P ≤ entropy μ univ Y (P.pair T) + entropy μ univ T (blank Ω) := by
  have bound := entropy_mono μ MeasurableSet.univ T (show P.refines (blank Ω) from
    fun x => by rw [blank_at]; exact subset_univ _)
  linarith only [balance μ univ Y P T,bound,entropy_nonneg μ MeasurableSet.univ T (P.pair Y)]

theorem triple (μ : Measure Ω) [IsFiniteMeasure μ] (P : Cells Ω)
    {W D₁ D₂ D₃ R₁ R₂ R₃ : Cells Ω}
    (earlier : W.refines D₁) (middle : D₁.refines D₂) (later : D₂.refines D₃)
    (first : W.refines R₁) (second : D₁.refines R₂) (third : D₂.refines R₃) :
    entropy μ univ W P ≤ entropy μ univ W (blank Ω) -
      (entropy μ univ R₁ D₁ + entropy μ univ R₂ D₂ + entropy μ univ R₃ D₃) +
      (entropy μ univ R₁ (D₁.pair P) + entropy μ univ R₂ (D₂.pair P) +
       entropy μ univ R₃ (D₃.pair P)) := by
  have a := gain μ MeasurableSet.univ R₁ D₁ P W earlier first
  have b := gain μ MeasurableSet.univ R₂ D₂ P D₁ middle second
  have c := gain μ MeasurableSet.univ R₃ D₃ P D₂ later third
  have h := entropy_mono μ MeasurableSet.univ P (show D₃.refines (blank Ω) from
    fun x => by rw [blank_at]; exact subset_univ _)
  have eq := balance μ univ W (blank Ω) P
  rw [pair_unit,pair_unit] at eq
  linarith only [a,b,c,h,eq]

end CutOverlaps.History.Route
