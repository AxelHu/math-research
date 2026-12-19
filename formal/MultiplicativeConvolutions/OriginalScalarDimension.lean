import MultiplicativeConvolutions.ScalarExactInputs
import MultiplicativeConvolutions.LowerEntropyToLocal

/-! The introductory identification used to describe s: the all-real-depth entropy ratio actually converges, its limit is the a.e. local dimension and is the full-measure Hausdorff dimension of the original finite signed affine law. -/
noncomputable section
namespace MultiplicativeConvolutions.OriginalScalarDimension
open Set MeasureTheory Filter Topology Metric
open MultiplicativeConvolutions.ScalarExactInputs MultiplicativeConvolutions.LowerEntropyToLocal
open MultiplicativeConvolutions.IntegerGridMarginal MultiplicativeConvolutions.BareAffineSystem
open MultiplicativeConvolutions.CanonicalRateParameters MultiplicativeConvolutions.GlobalAnalyticSublevel
open DiagonalDimension
open scoped ENNReal
variable {m : ℕ} [NeZero m]
theorem coded_dimension_agrees (b s : Fin m→ℝ) (hs : ∀ j,0 < |s j| ∧ |s j|<1)
    (μ : Measure (Fin m)) [IsProbabilityMeasure μ] (hp : ∀ j,0<μ {j}) (hn : (rawLaw (invariantCode b s hs) μ).support.Nontrivial) :
    let ν:=rawLaw (invariantCode b s hs) μ
    Tendsto (fun t : ℝ=>integerEntropy ν t/t) atTop (𝓝 (lowerDimension ν)) ∧
      (∀ᵐ x ∂ν,Tendsto (localSlope ν x) (𝓝[>] 0) (𝓝 (lowerDimension ν))) ∧
      (∀ T : Set ℝ,ν T≠0→ENNReal.ofReal (lowerDimension ν)≤dimH T) ∧
      ∃ T : Set ℝ,MeasurableSet T ∧ ν Tᶜ=0 ∧ dimH T=ENNReal.ofReal (lowerDimension ν):=by
  let C:=invariantCode b s hs
  let ν:=rawLaw C μ
  letI : IsProbabilityMeasure ν:=inferInstanceAs (IsProbabilityMeasure (rawLaw C μ))
  obtain ⟨d,hd,h⟩:=exact_dimension C μ b s (map_formula b s hs) hs hp hn
  have ht:=real_grid_limit ν ⌈C.D+|C.center|⌉₊ (original_bound C μ _ (Nat.le_ceil _)) hd h
  have he : lowerDimension ν=d:=ht.liminf_eq
  change Tendsto _ _ (𝓝 (lowerDimension ν)) ∧ (∀ᵐ x ∂ν,Tendsto _ _ (𝓝 (lowerDimension ν))) ∧ _ ∧ _
  rw [he]
  exact ⟨ht,h,hausdorff_of_local ν h⟩
end MultiplicativeConvolutions.OriginalScalarDimension
