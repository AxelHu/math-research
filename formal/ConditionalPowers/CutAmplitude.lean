import ConditionalPowers.ActualDerivativeBand
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic

/-! Smoothness of the actual cutoff parameter amplitude. A single
finite law on phase labels and complex weights makes dominated
Fourier differentiation apply without assuming an atomic source. -/
noncomputable section
namespace ConditionalPowers.CutAmplitude
open MeasureTheory GaussianPairs ParametricWave ObservedGaussian
open scoped FourierTransform RealInnerProductSpace ContDiff
variable {X V W : Type*} [MeasurableSpace X]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

theorem weighted_phase_smooth (μ : Measure X) [IsFiniteMeasure μ]
    (label : X→W) (hlabel : Measurable label) (w : X→ℂ) (hw : Measurable w)
    (R B : ℝ) (hlabelB : ∀ x, ‖label x‖≤R) (hwB : ∀ x, ‖w x‖≤B) :
    ContDiff ℝ ∞ (fun u : W => ∫ x, w x * wave u (label x) ∂μ) := by
  let code (x : X) : W × ℂ := (label x,w x)
  let ν := μ.map code
  letI : IsFiniteMeasure ν := by dsimp only [ν]; infer_instance
  have hm : Measurable code := hlabel.prodMk hw
  let L := (innerSL ℝ (E:=W)).comp (ContinuousLinearMap.fst ℝ W ℂ)
  have hi (n : ℕ) : Integrable (fun p : W × ℂ => ‖p‖^n * ‖p.2‖) ν := by
    refine Integrable.of_bound ((continuous_norm.pow n).mul (continuous_norm.comp continuous_snd)).aestronglyMeasurable
      ((max (max R B) 0)^n * max B 0) ?_
    rw [ae_map_iff hm.aemeasurable]
    · exact Filter.Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (by positivity),Prod.norm_def]
        exact mul_le_mul (pow_le_pow_left₀ (by positivity)
          ((max_le_max (hlabelB x) (hwB x)).trans (le_max_left _ _)) _) ((hwB x).trans (le_max_left _ _))
          (norm_nonneg _) (by positivity)
    · exact measurableSet_le ((continuous_norm.pow n).mul (continuous_norm.comp
        continuous_snd)).measurable.norm measurable_const
  have H : ContDiff ℝ ∞ (VectorFourier.fourierIntegral 𝐞 ν L.toLinearMap₁₂ Prod.snd) :=
    VectorFourier.contDiff_fourierIntegral L (fun n _ => hi n)
  convert H using 1
  funext u
  unfold VectorFourier.fourierIntegral
  dsimp only [ν]
  rw [integral_map hm.aemeasurable]
  · apply integral_congr_ae
    filter_upwards with x
    change w x * wave u (label x) = 𝐞 (-⟪label x,u⟫) • w x
    rw [Circle.smul_def,Real.fourierChar_apply,smul_eq_mul,wave,
      real_inner_comm u (label x),mul_comm (w x) _]
    exact congrArg (fun r : ℝ => Complex.exp ((r:ℂ)*Complex.I)*w x) (by ring)
  · change AEStronglyMeasurable (fun p : W × ℂ => (𝐞 (-(L p u))) • p.2) ν
    exact (Real.continuous_fourierChar.comp
      (((ContinuousLinearMap.apply ℝ ℝ u).comp L).continuous.neg)).smul continuous_snd
        |>.aestronglyMeasurable

/-- The actual affine observation amplitude is smooth in the whole
parameter space when the derivative map and source are bounded. -/
theorem affine_amplitude_smooth (μ : Measure X) [IsFiniteMeasure μ] (P : X→V)
    (hP : Measurable P) (T : X→W→L[ℝ] V) (ξ : V)
    (hT : Measurable (fun x => (T x).adjoint ξ))
    (R : ℝ) (hTb : ∀ x, ‖(T x).adjoint ξ‖≤R) :
    ContDiff ℝ ∞ (fun u : W => observedTransform μ (fun x => P x+T x u) 1 ξ) := by
  have hw : Measurable (fun x => wave ξ (P x)) :=
    (show Continuous (fun y : V => wave ξ y) by unfold wave; fun_prop).measurable.comp hP
  have H := weighted_phase_smooth μ (fun x => (T x).adjoint ξ) hT
    (fun x => wave ξ (P x)) hw R 1 hTb (fun x => (wave_norm ξ (P x)).le)
  convert H using 1
  funext u
  apply integral_congr_ae
  filter_upwards with x
  simp only [Pi.one_apply,one_mul]
  have he : wave ξ (P x+T x u) = wave ξ (P x) * wave ξ (T x u) :=
    map_mul (char ξ) (Multiplicative.ofAdd (P x)) (Multiplicative.ofAdd (T x u))
  rw [he]
  congr 1
  rw [wave,wave,← (T x).adjoint_inner_left u ξ,real_inner_comm ((T x).adjoint ξ) u]

/-- Real smooth compact parameter cutoff applied to the observed
affine amplitude gives a genuine Schwartz Fourier coefficient. -/
def cutSchwartz (μ : Measure X) [IsFiniteMeasure μ] (P : X→V) (hP : Measurable P)
    (T : X→W→L[ℝ] V) (ξ : V) (hT : Measurable (fun x => (T x).adjoint ξ))
    (R : ℝ) (hTb : ∀ x, ‖(T x).adjoint ξ‖≤R)
    (χ : SchwartzMap W ℂ) (hχ : HasCompactSupport (χ : W→ℂ)) : SchwartzMap W ℂ :=
  (hχ.mul_right :
    HasCompactSupport (fun u => χ u * observedTransform μ (fun x => P x+T x u) 1 ξ)).toSchwartzMap
      (χ.smooth'.mul (affine_amplitude_smooth μ P hP T ξ hT R hTb))

end ConditionalPowers.CutAmplitude
