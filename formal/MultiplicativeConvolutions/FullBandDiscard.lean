import MultiplicativeConvolutions.KernelSmoothMixture
import MultiplicativeConvolutions.TruePieceMeasure
/-! Account for the discarded complement at the original kernel norm; only fixed-parameter restrictions are chosen. -/
noncomputable section
namespace MultiplicativeConvolutions.FullBandDiscard
open Set MeasureTheory Filter ProbabilityTheory
open MultiplicativeConvolutions.MeasureLawFourier MultiplicativeConvolutions.MeasureBandConvolution
open MultiplicativeConvolutions.TruePieceMeasure
open scoped ENNReal
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
theorem add_piece (μ ν : Measure V) [IsFiniteMeasure μ] [IsFiniteMeasure ν] {f : V→ℂ}
    (hf : Continuous f) (hi : Integrable f) {B : ℝ} (hb : ∀ x,‖f x‖≤B) :
    (∫ x,‖smoothLaw (μ+ν) f x‖) ≤ (∫ x,‖smoothLaw μ f x‖)+ν.real univ*(∫ x,‖f x‖) := by
  have hab (x : V) (M : Measure V) [IsFiniteMeasure M] : Integrable (fun y=>f (x-y)) M :=
    Integrable.of_bound (hf.comp (continuous_const.sub continuous_id)).aestronglyMeasurable B (Eventually.of_forall (fun y=>hb (x-y)))
  have h (x : V) : smoothLaw (μ+ν) f x=smoothLaw μ f x+smoothLaw ν f x:=integral_add_measure (hab x μ) (hab x ν)
  calc
    _ ≤ ∫ x, ‖smoothLaw μ f x‖+‖smoothLaw ν f x‖ :=
      integral_mono (smoothLaw_integrable _ hi hf).norm ((smoothLaw_integrable _ hi hf).norm.add (smoothLaw_integrable _ hi hf).norm)
        (fun x=>by rw [h];exact norm_add_le _ _)
    _ = _ + (∫ x,‖smoothLaw ν f x‖):=integral_add (smoothLaw_integrable _ hi hf).norm (smoothLaw_integrable _ hi hf).norm
    _ ≤ _ :=add_le_add_right (smoothLaw_l1_bound ν hi hf) _

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
theorem count_restricted (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure Y) [IsProbabilityMeasure ν]
    (S : Set X) (hS : MeasurableSet S) (T : X×Y→V) (hT : Measurable T) {f : V→ℂ}
    (hf : Continuous f) (hi : Integrable f) {B : ℝ} (hb : ∀ x,‖f x‖≤B) :
    (∫ x,‖smoothLaw ((μ.prod ν).map T) f x‖)≤(∫ x,‖smoothLaw (((μ.restrict S).prod ν).map T) f x‖)+
      (μ.real Sᶜ)*(∫ x,‖f x‖) := by
  let Q (U : Set X):=((μ.restrict U).prod ν).map T
  have h : (μ.prod ν).map T=Q S+Q Sᶜ:=by
    dsimp [Q]
    rw [←Measure.map_add _ _ hT,←Measure.add_prod,Measure.restrict_add_restrict_compl hS]
  have hm : (Q Sᶜ).real univ=μ.real Sᶜ:=by
    dsimp [Q,measureReal_def]
    rw [Measure.map_apply hT MeasurableSet.univ,preimage_univ,←univ_prod_univ,Measure.prod_prod,measure_univ (μ:=ν),
      mul_one,Measure.restrict_apply MeasurableSet.univ,univ_inter]
  rw [h,←hm]
  exact add_piece _ _ hf hi hb
end MultiplicativeConvolutions.FullBandDiscard
