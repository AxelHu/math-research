import MultiplicativeConvolutions.OriginalScalarDimension
import MultiplicativeConvolutions.ProductLawSplitting

/-! All finite self-similar probabilities, including point laws. -/
noncomputable section
namespace MultiplicativeConvolutions.ScalarDimensionAllLaws
open Set MeasureTheory Filter Topology Metric
open MultiplicativeConvolutions.OriginalScalarDimension MultiplicativeConvolutions.ProductLawSplitting
open MultiplicativeConvolutions.ScalarEntropyDimension MultiplicativeConvolutions.LowerEntropyToLocal
open MultiplicativeConvolutions.BareAffineSystem MultiplicativeConvolutions.GlobalAnalyticSublevel MultiplicativeConvolutions.IntegerGridMarginal
open DiagonalDimension
open scoped ENNReal
variable {m : ℕ} [NeZero m]
theorem all_scalar_dimensions (b s : Fin m→ℝ) (hs : ∀ j,0 < |s j| ∧ |s j|<1)
    (μ : Measure (Fin m)) [IsProbabilityMeasure μ] (hp : ∀ j,0<μ {j}) :
    let ν:=rawLaw (invariantCode b s hs) μ
    Tendsto (fun t : ℝ=>integerEntropy ν t/t) atTop (𝓝 (lowerDimension ν)) ∧
      (∀ᵐ x ∂ν,Tendsto (localSlope ν x) (𝓝[>] 0) (𝓝 (lowerDimension ν))) ∧
      (∀ T : Set ℝ,ν T≠0→ENNReal.ofReal (lowerDimension ν)≤dimH T) ∧
      ∃ T : Set ℝ,MeasurableSet T ∧ ν Tᶜ=0 ∧ dimH T=ENNReal.ofReal (lowerDimension ν):=by
  let ν:=rawLaw (invariantCode b s hs) μ
  letI : IsProbabilityMeasure ν:=inferInstanceAs (IsProbabilityMeasure (rawLaw (invariantCode b s hs) μ))
  by_cases hn : ν.support.Nontrivial
  · exact coded_dimension_agrees b s hs μ hp hn
  obtain ⟨c,he,_⟩:=point_or_nontrivial ν hn
  change Tendsto (fun t : ℝ=>integerEntropy ν t/t) atTop (𝓝 (lowerDimension ν)) ∧
    (∀ᵐ x ∂ν,Tendsto (localSlope ν x) (𝓝[>] 0) (𝓝 (lowerDimension ν))) ∧
    (∀ T : Set ℝ,ν T≠0→ENNReal.ofReal (lowerDimension ν)≤dimH T) ∧
    ∃ T : Set ℝ,MeasurableSet T ∧ ν Tᶜ=0 ∧ dimH T=ENNReal.ofReal (lowerDimension ν)
  rw [he,dirac_dimension]
  have hlocal : ∀ᵐ x ∂Measure.dirac c,Tendsto (localSlope (Measure.dirac c) x) (𝓝[>] 0) (𝓝 0):=by
    rw [ae_dirac_eq]
    apply tendsto_const_nhds.congr'
    filter_upwards [small_radii] with r hr
    simp [localSlope,Measure.real,Measure.dirac_apply' _ isOpen_ball.measurableSet,mem_ball_self hr.1]
  have hb : ∀ᵐ (x : ℝ) ∂Measure.dirac c, |x|≤(⌈|c|⌉₊:ℝ):=by simpa using (Nat.le_ceil |c|)
  exact ⟨real_grid_limit _ _ hb le_rfl hlocal,hlocal,hausdorff_of_local _ hlocal⟩
end MultiplicativeConvolutions.ScalarDimensionAllLaws
