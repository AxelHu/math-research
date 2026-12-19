import ConditionalPowers.BandFiniteMixture
import ConditionalPowers.WindowLayer
import Mathlib.Tactic
noncomputable section
open Set Function MeasureTheory Metric
open scoped ENNReal
namespace ConditionalPowers.OriginalPlaneWindowMean
open BandDeletion LocalizedTail TubeGridLabels WindowLayer
variable {X F W Y V:Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
/-- Exact pullback of the raw perturbation-law integral in Proposition
4.2 to the original Grassmann window law. No measurable inverse,
disintegration, or frequency-dependent change of chart is needed. -/
theorem pull {b:ℕ} [MeasurableSpace (F→L[ℝ]V)] [BorelSpace (F→L[ℝ]V)]
    (ξ:Measure X) [SFinite ξ] (ν:Measure (E b)) (g:V→ℂ) (hg:Measurable g)
    (emb:X→L[ℝ]F) (H:W→L[ℝ]V) (T:W→L[ℝ]Y) (J:F→L[ℝ]W) (C:E b→L[ℝ](Y→L[ℝ]V))
    (a:E b) (M:ℝ) (hM:0<M):
    let P:=(H+(C a).comp T).comp J
    let U:=fun x:E b=>(C (M • (x-a))).comp (T.comp J)
    (∫⁻ x,bandNorm g (ξ.map (((H+(C x).comp T).comp J) ∘ emb)) ∂ν)=
      ∫⁻ V,bandNorm g (ξ.map ((P+M⁻¹ • V) ∘ emb)) ∂ν.map U := by
  intro P U
  let f:=fun V:F→L[ℝ]V=>bandNorm g (ξ.map ((P+M⁻¹ • V) ∘ emb))
  have meas:Measurable f:=by
    let q:=fun z:(F→L[ℝ]V)×X=>(P+M⁻¹ • z.1) (emb z.2)
    have hq:Continuous q:=(continuous_const.add (continuous_const.smul continuous_fst)).clm_apply (emb.continuous.comp continuous_snd)
    exact BandFiniteMixture.band_norm_moving_map ξ g hg q hq.measurable
  have hU:Continuous U:=(C.continuous.comp (continuous_const.smul (continuous_id.sub continuous_const))).clm_comp continuous_const
  change _=∫⁻ V,f V ∂ν.map U
  rw [lintegral_map meas hU.measurable]
  apply lintegral_congr;intro x
  have eq':P+M⁻¹ • U x=(H+(C x).comp T).comp J:=by
    ext w
    change H (J w)+C a (T (J w))+M⁻¹ • C (M • (x-a)) (T (J w))=H (J w)+C x (T (J w))
    rw [map_smul,ContinuousLinearMap.smul_apply,smul_smul,inv_mul_cancel₀ hM.ne',one_smul,map_sub,ContinuousLinearMap.sub_apply]
    abel
  dsimp only [f];rw [eq']
#print axioms pull
end ConditionalPowers.OriginalPlaneWindowMean
