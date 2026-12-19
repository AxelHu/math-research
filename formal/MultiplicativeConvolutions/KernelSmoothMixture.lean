import MultiplicativeConvolutions.MeasureBandConvolution
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.MeasureComp

/-! The norm of a smoothed measure mixture is bounded by the average of the original component norms. This makes it unnecessary to select good restrictions jointly across representatives. -/
noncomputable section
namespace MultiplicativeConvolutions.KernelSmoothMixture
open MeasureTheory ProbabilityTheory Filter Set
open MultiplicativeConvolutions.MeasureBandConvolution
open scoped ENNReal ProbabilityTheory
variable {X V : Type*} [MeasurableSpace X] [NormedAddCommGroup V] [MeasurableSpace V] [BorelSpace V]
  [SecondCountableTopology V]
theorem measurable_smoothed (κ : Kernel X V) [IsFiniteKernel κ] {f : V→ℂ} (hf : Continuous f) :
    StronglyMeasurable (fun p : V×X=>smoothLaw (κ p.2) f p.1) := by
  let K : Kernel (V×X) V:=κ.comap (Prod.snd : V×X→X) measurable_snd
  have h : StronglyMeasurable (fun z : (V×X)×V=>f (z.1.1-z.2)) :=
    (hf.measurable.comp ((measurable_fst.comp measurable_fst).sub measurable_snd)).stronglyMeasurable
  exact h.integral_kernel_prod_right' (κ:=K)
theorem mixture_bound (σ : Measure V) [SFinite σ]
    (κ : Kernel X V) [IsFiniteKernel κ] (P : Measure X) [IsFiniteMeasure P]
    {f : V→ℂ} (hf : Continuous f) {M : ℝ} (hM : ∀ x,‖f x‖≤M) :
    (∫⁻ x, ‖smoothLaw (κ ∘ₘ P) f x‖ₑ ∂σ) ≤ ∫⁻ z, (∫⁻ x, ‖smoothLaw (κ z) f x‖ₑ ∂σ) ∂P := by
  have he (x : V) : smoothLaw (κ ∘ₘ P) f x=∫ z,smoothLaw (κ z) f x ∂P := by
    have hi : Integrable (fun y=>f (x-y)) (κ ∘ₘ P):= Integrable.of_bound
      (hf.comp (continuous_const.sub continuous_id)).aestronglyMeasurable M (Eventually.of_forall (fun y=>hM (x-y)))
    rw [Measure.comp_eq_comp_const_apply] at hi
    unfold smoothLaw
    rw [Measure.comp_eq_comp_const_apply,Kernel.integral_comp hi]
    rfl
  calc
    _ ≤ ∫⁻ x,∫⁻ z,‖smoothLaw (κ z) f x‖ₑ ∂P ∂σ := lintegral_mono (fun x=>by rw [he];exact enorm_integral_le_lintegral_enorm _)
    _ = _ := lintegral_lintegral_swap (measurable_smoothed κ hf).enorm.aemeasurable
end MultiplicativeConvolutions.KernelSmoothMixture
