import ConditionalPowers.PhaseDerivatives
import ConditionalPowers.ObservedGaussian

/-! The bounded line derivative of the actual observed Fourier
amplitude, with its multiplier on the original source space. -/
noncomputable section
namespace ConditionalPowers.ParametricWave

open MeasureTheory GaussianPairs ObservedGaussian PhaseDerivatives
open scoped RealInnerProductSpace
variable {X V : Type*} [MeasurableSpace X] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

def drift (ξ q : V) : ℝ := -2*Real.pi*⟪ξ,q⟫

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem wave_phase_factor (ξ p q : V) (t : ℝ) :
    wave ξ (p+t • q) = wave ξ p * phase t (drift ξ q) := by
  rw [GaussianPairs.wave,GaussianPairs.wave,phase,frequencyFactor,drift,← Complex.exp_add,
    inner_add_right,real_inner_smul_right]
  congr 1
  push_cast
  ring

omit [FiniteDimensional ℝ V] in
theorem line_observation_derivatives (μ : Measure X) [IsFiniteMeasure μ]
    (P Q : X → V) (hP : Measurable P) (hQ : Measurable Q)
    (f : X → ℂ) (hf : Measurable f) (ξ : V) (n : ℕ)
    {B S : ℝ} (hB : 0≤B)
    (hfB : ∀ᵐ x ∂μ, ‖f x‖≤B) (hS : ∀ᵐ x ∂μ, |drift ξ (Q x)|≤S) :
    iteratedDeriv n (fun t : ℝ => observedTransform μ (fun x => P x+t • Q x) f ξ) =
      fun t : ℝ => observedTransform μ (fun x => P x+t • Q x)
        (fun x => f x*(frequencyFactor (drift ξ (Q x)))^n) ξ := by
  let s (x : X) := drift ξ (Q x)
  let b (x : X) := f x * wave ξ (P x)
  have hs : Measurable s := by unfold s drift; fun_prop
  have hw : Continuous (fun p : V => wave ξ p) := by unfold wave; fun_prop
  have hbm : Measurable b := hf.mul (hw.measurable.comp hP)
  have hbb : ∀ᵐ x ∂μ, ‖b x‖≤B :=
    hfB.mono fun x hx => by simpa only [b,norm_mul,wave_norm,mul_one] using hx
  have he : (fun t : ℝ => observedTransform μ (fun x=>P x+t •Q x) f ξ) =
      fun t => ∫ x, b x * phase t (s x) ∂μ := by
    funext t
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun x => ?_
    change f x*wave ξ (P x+t •Q x)=_
    rw [wave_phase_factor]
    simp only [b,s,mul_assoc]
  rw [he,iterated_phase_deriv μ s hs b hbm hB hbb hS]
  funext t
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun x => ?_
  change momentTerm s b n t x =
      (f x*(frequencyFactor (drift ξ (Q x)))^n)*wave ξ (P x+t • Q x)
  rw [wave_phase_factor]
  simp only [momentTerm,b,s]
  ring

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem bounded_scaled_drift (ξ q : V) {D C M : ℝ}
    (hM : 0<M) (hD : 0≤D) (hξ : ‖ξ‖≤D*M) (hq : ‖q‖≤C/M) :
    |drift ξ q|≤2*Real.pi*D*C := by
  unfold drift
  rw [abs_mul,abs_of_nonpos (by nlinarith [Real.pi_pos] : -2*Real.pi≤0),
    show -(-2*Real.pi)=2*Real.pi by ring]
  calc
    _ ≤ (2*Real.pi)*(‖ξ‖*‖q‖) :=
      mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by positivity)
    _ ≤ (2*Real.pi)*((D*M)*(C/M)) := mul_le_mul_of_nonneg_left
      (mul_le_mul hξ hq (norm_nonneg _) (mul_nonneg hD hM.le)) (by positivity)
    _ = _ := by field_simp

end ConditionalPowers.ParametricWave
