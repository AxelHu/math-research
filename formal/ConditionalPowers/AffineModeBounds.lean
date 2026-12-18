import ConditionalPowers.ActualTorusSeries
import ConditionalPowers.BandGain

/-! Measurability and absolute uniform bounds on the Euclidean
coefficients used by the actual transverse operator. -/
noncomputable section
set_option maxHeartbeats 1000000
namespace ConditionalPowers.AffineModeBounds
open MeasureTheory Set GaussianPairs ObservedGaussian CutAmplitude CutBandEnergy
  DirectionalIBP TorusChart TorusCharacter
open scoped FourierTransform ENNReal
variable {X V W : Type*} [MeasurableSpace X]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W]

theorem affine_coeff_measurable (μ : Measure X) [IsFiniteMeasure μ] (P : X→V)
    (hP : Measurable P) (T : X→W→L[ℝ] V)
    (hT : Measurable (fun p : W × X => T p.2 p.1))
    (hT' : ∀ ξ, Measurable (fun x => (T x).adjoint ξ))
    (R : V→ℝ) (hTb : ∀ ξ x, ‖(T x).adjoint ξ‖≤R ξ)
    (χ : SchwartzMap W ℂ) (hχ : HasCompactSupport (χ : W→ℂ)) (w : W) :
    Measurable (fun ξ => 𝓕 (cutSchwartz μ P hP T ξ (hT' ξ) (R ξ) (hTb ξ) χ hχ : W→ℂ) w) := by
  let G (ξ : V) := cutSchwartz μ P hP T ξ (hT' ξ) (R ξ) (hTb ξ) χ hχ
  have hObs : Measurable (fun p : V × W =>
      observedTransform μ (fun x => P x+T x p.2) 1 p.1) := by
    have hPair : Measurable (fun q : (V × W) × X => P q.2 + T q.2 q.1.2) :=
      (hP.comp measurable_snd).add (hT.comp (measurable_fst.snd.prodMk measurable_snd))
    have hWave : Measurable (fun q : (V × W) × X => wave q.1.1 (P q.2+T q.2 q.1.2)) :=
      continuous_wave_pair.measurable.comp (measurable_fst.fst.prodMk hPair)
    simpa only [observedTransform,Pi.one_apply,one_mul] using hWave.stronglyMeasurable.integral_prod_right'.measurable
  have hX : Measurable (fun p : V × W => G p.1 p.2) := by
    change Measurable (fun p : V × W =>
      χ p.2 * observedTransform μ (fun x => P x+T x p.2) 1 p.1)
    exact (χ.continuous.measurable.comp measurable_snd).mul hObs
  have hW : Measurable (fun x : W => wave w x) :=
    (show Continuous (fun x : W => wave w x) by unfold wave; fun_prop).measurable
  have hC : Measurable (fun p : V × W => wave w p.2*G p.1 p.2) :=
    (hW.comp measurable_snd).mul hX
  have e (ξ : V) : (∫ u : W, wave w u*G ξ u) = 𝓕 (G ξ : W→ℂ) w := by
    have H := ConditionalPowers.TorusSeries.cutoff_box_coefficient (G ξ : W→ℂ) univ
      (fun _ hx => (hx (mem_univ _)).elim) w
    rwa [setIntegral_univ] at H
  change Measurable (fun ξ => 𝓕 (G ξ : W→ℂ) w)
  simp_rw [← e]
  exact hC.stronglyMeasurable.integral_prod_right'.measurable

theorem affine_coeff_bound (μ : Measure X) [IsFiniteMeasure μ] (hμ : μ univ≤1)
    (P : X→V) (hP : Measurable P) (T : X→W→L[ℝ] V) (ξ : V)
    (hT : Measurable (fun x => (T x).adjoint ξ))
    (R : ℝ) (hTb : ∀ x, ‖(T x).adjoint ξ‖≤R)
    (χ : SchwartzMap W ℂ) (hχ : HasCompactSupport (χ : W→ℂ)) (w : W) :
    ‖𝓕 (cutSchwartz μ P hP T ξ hT R hTb χ hχ : W→ℂ) w‖≤∫ u : W,‖χ u‖ := by
  let G := cutSchwartz μ P hP T ξ hT R hTb χ hχ
  have e : (∫ u : W, wave w u*G u) = 𝓕 (G : W→ℂ) w := by
    have H := ConditionalPowers.TorusSeries.cutoff_box_coefficient (G : W→ℂ) univ
      (fun _ hx => (hx (mem_univ _)).elim) w
    rwa [setIntegral_univ] at H
  have hh : μ.real univ≤1 := by
    rw [measureReal_def,← ENNReal.toReal_one]
    exact ENNReal.toReal_mono (by simp) hμ
  change ‖𝓕 (G : W→ℂ) w‖≤_
  rw [← e]
  refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun _ => norm_nonneg _) χ.integrable.norm
    (Filter.Eventually.of_forall fun u => ?_))
  change ‖wave w u * (χ u * observedTransform μ (fun x => P x+T x u) 1 ξ)‖ ≤ _
  rw [norm_mul,wave_norm,one_mul,norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _)
    ((observed_transform_bound μ _ 1 (by simp) ξ).trans hh)

end ConditionalPowers.AffineModeBounds
