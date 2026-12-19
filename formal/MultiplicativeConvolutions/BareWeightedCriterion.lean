import MultiplicativeConvolutions.OriginalWeightedCriterion
import MultiplicativeConvolutions.BareAffineSystem
/-! Paper-level statement on finite signed affine coefficients, original probabilities and derivative ranks. -/
noncomputable section
namespace MultiplicativeConvolutions.BareWeightedCriterion
open MultiplicativeConvolutions.BareAffineSystem MultiplicativeConvolutions.OriginalWeightedCriterion MultiplicativeConvolutions.WeightedCriterion
open Set Filter Metric MeasureTheory Module
open MultiplicativeConvolutions.CompactSubsystemCoding
open MultiplicativeConvolutions.IntegerGridMarginal
open MultiplicativeConvolutions.CoordinateBallEnergy MultiplicativeConvolutions.TrueCylinderResampling
open MultiplicativeConvolutions.RawCodedDensityCover
variable {I : Type*} [Fintype I] {n : I→ℕ} [∀ i,NeZero (n i)]
  (b s : ∀ i,Fin (n i)→ℝ) (hs : ∀ i j,0 < |s i j| ∧ |s i j|<1)
  (μ : ∀ i,Measure (Fin (n i))) [∀ i,IsProbabilityMeasure (μ i)]
variable [DecidableEq I] [Nonempty I] {q : ℕ} [NeZero q]
theorem bare_weighted (hp : ∀ i j,0<μ i {j}) (hn : ∀ i,(laws b s hs μ i).support.Nontrivial)
    {Ω : Set (I→ℝ)} (hΩ : IsOpen Ω) (hcΩ : IsPreconnected Ω) (F : (I→ℝ)→Fin q→ℝ)
    (hF : AnalyticOnNhd ℝ F Ω) (hne : Ω.Nonempty)
    (hW : Condition hne F (fun i=>lowerDimension (laws b s hs μ i))) :
    ((Measure.pi (laws b s hs μ)).restrict Ω).map (fun x=>eucl (F x))≪volume ∧
      ∃ h : ℕ,1<h ∧ rawAt h (pathLaw μ) (fun w=>eucl (F (fun i=>(invariantCode (b i) (s i) (hs i)).code (w i))))
        {w | (fun i=>(invariantCode (b i) (s i) (hs i)).code (w i))∈Ω} :=
  original_weighted_criterion (fun i=>invariantCode (b i) (s i) (hs i)) μ b s (fun i=>map_formula (b i) (s i) (hs i)) hs hp hn hΩ hcΩ F hF hne hW
end MultiplicativeConvolutions.BareWeightedCriterion
