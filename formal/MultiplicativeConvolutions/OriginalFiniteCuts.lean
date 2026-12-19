import MultiplicativeConvolutions.FiniteCutCriterion
import MultiplicativeConvolutions.BareWeightedCriterion

/-! The positive, strict finite-cut implication for the actual signed affine input laws. The opposite strict inequality is a different assertion. -/
noncomputable section
namespace MultiplicativeConvolutions.OriginalFiniteCuts
open Set MeasureTheory Matrix
open MultiplicativeConvolutions.FiniteCutCriterion MultiplicativeConvolutions.SeparableDifferential
open MultiplicativeConvolutions.BareWeightedCriterion MultiplicativeConvolutions.BareAffineSystem
open MultiplicativeConvolutions.IntegerGridMarginal MultiplicativeConvolutions.NonAffineSlopeVariation
open MultiplicativeConvolutions.ScalarEntropyDimension MultiplicativeConvolutions.CoordinateBallEnergy
variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I] {n : I→ℕ} [∀ i,NeZero (n i)] {q : ℕ} [NeZero q]
theorem positive_finite_cuts
    (b s : ∀ i,Fin (n i)→ℝ) (hs : ∀ i j,0 < |s i j| ∧ |s i j|<1)
    (μ : ∀ i,Measure (Fin (n i))) [∀ i,IsProbabilityMeasure (μ i)]
    (hp : ∀ i j,0<μ i {j}) (hn : ∀ i,(laws b s hs μ i).support.Nontrivial)
    {Ω : I→Set ℝ} (ho : ∀ i,IsOpen (Ω i)) (hc : ∀ i,IsPreconnected (Ω i)) (hne : ∀ i,(Ω i).Nonempty)
    (A : Matrix (Fin q) I ℝ) {φ : I→ℝ→ℝ} (hf : ∀ i,AnalyticOnNhd ℝ (φ i) (Ω i)) (hna : ∀ i,NonAffine (Ω i) (φ i))
    (hcuts : Cuts A (fun i=>lowerDimension (laws b s hs μ i))) :
    ((Measure.pi (laws b s hs μ)).restrict (box Ω)).map (fun x=>eucl (separated A φ x))≪volume:=
  (bare_weighted b s hs μ hp hn (open_box ho) (connected_box hc) _ (analytic A hf) (nonempty_box hne)
    (weighted_of_cuts ho hc hne A hf hna _ (fun i=>coded_dimension_le_one (invariantCode _ _ (hs i)) (μ i)) hcuts)).1
end MultiplicativeConvolutions.OriginalFiniteCuts
