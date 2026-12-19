import ConditionalPowers.OriginalAffineBandScale
import ConditionalPowers.OriginalTransferFrequency
import ConditionalPowers.SchwartzBounds
import Mathlib.Tactic
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace ConditionalPowers.OriginalTaylorBand
open PhysicalBandDensity SchwartzLowPass SchwartzBounds BandDeletion LocalizedTail
variable {X V:Type*} [MeasurableSpace X] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
/-- A pointwise error in the observation changes its *physical dyadic
band* by at most three first-derivative budgets times the frequency.
This controls the original law, not just the two kernel values. -/
theorem delta_le (μ:Measure X) [IsFiniteMeasure μ] (φ:SchwartzMap V ℝ) (f g:X→V) (hf:Measurable f) (hg:Measurable g)
    (τ:ℝ≥0∞) (hτ:∀ x,‖g x-f x‖ₑ≤τ) (A:ℝ) (hA:0<A):
    bandNorm (delta φ A) (μ.map f)≤bandNorm (delta φ A) (μ.map g)+
        (3*(∫⁻ z,‖fderiv ℝ φ z‖ₑ)*ENNReal.ofReal A)*τ*μ univ := by
  let N:=∫⁻ z,‖fderiv ℝ φ z‖ₑ
  let F:=fun a=>smooth φ a (μ.map f)
  let G:=fun a=>smooth φ a (μ.map g)
  have smooth_map (v:X→V) (hv:Measurable v) (a:ℝ) (z:V):smooth φ a (μ.map v) z=TaylorSmoothing.smoothed μ (kernel φ a) v z:=
    integral_map hv.aemeasurable (((continuous_kernel φ a).measurable.comp (measurable_const.sub measurable_id)).aestronglyMeasurable)
  have bound (a:ℝ) (ha:0<a):(∫⁻ z,‖F a z-G a z‖ₑ)≤(N*ENNReal.ofReal a)*τ*μ univ:=by
    have hi (v:X→V) (hv:Measurable v) (z:V):Integrable (fun x=>kernel φ a (z-v x)) μ:=
      Integrable.of_bound (((continuous_kernel φ a).measurable.comp (measurable_const.sub hv)).aestronglyMeasurable) _
        (Eventually.of_forall fun _=>kernel_bound φ a ha.le _)
    simpa only [F,G,smooth_map f hf,smooth_map g hg] using
      TaylorSmoothing.smoothed_perturbation_le μ volume (kernel φ a) (continuous_kernel φ a).measurable f g hf hg (hi f hf) (hi g hg) (N*ENNReal.ofReal a) τ hτ (kernel_shift φ ha)
  have ha:0<2*A:=by positivity
  have meas (v:X→V) (a:ℝ) (ha':0<a):AEStronglyMeasurable (smooth φ a (μ.map v)) volume:=(smooth_integrable φ _ ha').aestronglyMeasurable
  have hm:AEMeasurable (fun z=>‖G (2*A) z-G A z‖ₑ) volume:=((meas g _ ha).sub (meas g _ hA)).enorm
  have hm₂:AEMeasurable (fun z=>‖F (2*A) z-G (2*A) z‖ₑ) volume:=((meas f _ ha).sub (meas g _ ha)).enorm
  rw [delta_eq _ _ hA,delta_eq _ _ hA]
  change (∫⁻ z,‖F (2*A) z-F A z‖ₑ)≤(∫⁻ z,‖G (2*A) z-G A z‖ₑ)+_
  calc
    _ ≤ ∫⁻ z,‖G (2*A) z-G A z‖ₑ+(‖F (2*A) z-G (2*A) z‖ₑ+‖F A z-G A z‖ₑ):=by
      apply lintegral_mono;intro z
      have e:F (2*A) z-F A z=G (2*A) z-G A z+((F (2*A) z-G (2*A) z)-(F A z-G A z)):=by abel
      change ‖F (2*A) z-F A z‖ₑ≤_;rw [e];exact (enorm_add_le _ _).trans (add_le_add le_rfl enorm_sub_le)
    _ ≤ _:=by
      rw [lintegral_add_left' hm,lintegral_add_left' hm₂]
      apply add_le_add le_rfl
      exact (add_le_add (bound _ ha) (bound _ hA)).trans_eq (by rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2),ENNReal.ofReal_ofNat];dsimp only [N];ring)
#print axioms delta_le
end ConditionalPowers.OriginalTaylorBand
