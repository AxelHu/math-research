import ConditionalPowers.OriginalAnalyticRankTests
import ConditionalPowers.OriginalChartStrictness
import ConditionalPowers.OriginalPinProductNull
import Mathlib.Tactic
noncomputable section
open MeasureTheory Set Function
namespace ConditionalPowers.OriginalStarCentreRanks
open OriginalChartStrictness
variable {X Y:Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
/-- Different source test spaces are allowed different maximizers. Countable analytic nullity forces their full costs simultaneously at the original random centre; the statement remains true on every smaller rectangle. -/
theorem centre {ι:Type*} [Countable ι] (μ:Measure X) (O:Set X) (op:IsOpen O) (ne:O.Nonempty) (null:OriginalPinProductNull.familyNull μ O)
    (G:X→Y) (an:AnalyticOnNhd ℝ G O) (V:ι→Submodule ℝ X) (h:ι→ℝ) (t:ℝ) (src:∀ i,∃ x∈O,t≤rk (fderiv ℝ G x) (V i)+h i):
    ∀ B⊆O,∀ᵐ x ∂μ.restrict B,∀ i,t≤rk (fderiv ℝ G x) (V i)+h i:=by
  obtain ⟨m,hi,ae⟩:=OriginalAnalyticRankTests.simultaneous μ O op ne null G an V
  intro B sub
  apply ae_restrict_of_ae_restrict_of_subset sub
  filter_upwards [ae] with x hx
  intro i
  obtain ⟨y,hy,lt⟩:=src i
  change t≤(OriginalAnalyticRankTests.rankOn G (V i) x:ℝ)+h i
  rw [hx i]
  exact lt.trans (add_le_add (Nat.cast_le.mpr ((hi i).2 y hy)) le_rfl)
#print axioms centre
end ConditionalPowers.OriginalStarCentreRanks
