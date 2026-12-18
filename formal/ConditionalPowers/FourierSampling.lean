import ConditionalPowers.GaussianPairs
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! A fixed Schwartz reproducing kernel for finite Fourier amplitudes
whose physical positions lie inside one ball. -/
noncomputable section
namespace ConditionalPowers.FourierSampling

open MeasureTheory Metric GaussianPairs
open scoped RealInnerProductSpace FourierTransform ContDiff
variable {V I : Type*} [Fintype I] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem wave_sub_left (x y z : V) : wave (x-y) z = wave x z * wave y (-z) := by
  simp only [wave,←Complex.exp_add,inner_sub_left,inner_neg_right]
  congr 1
  push_cast
  ring

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem continuous_wave (z : V) : Continuous fun x : V => wave x z := by
  unfold wave
  fun_prop

theorem exists_cutoff_kernel (R : ℝ) (hR : 0<R) :
    ∃ g : SchwartzMap V ℂ, ∀ z : V, ‖z‖≤R → 𝓕 (g : V → ℂ) z=1 := by
  let ρ : ContDiffBump (0:V) := { rIn := R, rOut := R+1, rIn_pos := hR, rIn_lt_rOut := by linarith }
  let k : V → ℂ := fun x => (ρ x : ℂ)
  have hD : ContDiff ℝ ∞ k := Complex.ofRealCLM.contDiff.comp ρ.contDiff
  have hS : HasCompactSupport k :=
    ρ.hasCompactSupport.comp_left Complex.ofReal_zero
  let φ := hS.toSchwartzMap hD
  let g : SchwartzMap V ℂ := 𝓕⁻ φ
  refine ⟨g,fun z hz => ?_⟩
  have h : (𝓕 g : SchwartzMap V ℂ) = φ := FourierInvPair.fourier_fourierInv_eq φ
  rw [← SchwartzMap.fourier_coe, h]
  change (ρ z : ℂ) = 1
  rw [ρ.one_of_mem_closedBall (by simpa only [Metric.mem_closedBall,dist_zero_right,ρ] using hz)]
  simp

theorem integral_reproduce_wave (g : SchwartzMap V ℂ) (x z : V)
    (hg : 𝓕 (g : V → ℂ) (-z)=1) :
    (∫ y : V, g (x-y) * wave y z) = wave x z := by
  have hmp := (volume : Measure V).measurePreserving_sub_left x
  have hem := (MeasurableEquiv.subLeft x).measurableEmbedding
  have hmpEq := hmp.integral_comp hem (fun w : V => g w*wave (x-w) z)
  calc
    _ = ∫ w : V, g w*wave (x-w) z := by
      simpa only [sub_sub_cancel] using hmpEq
    _ = ∫ w : V, wave x z*(g w*wave w (-z)) := by
      simp_rw [wave_sub_left]
      apply integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
      ring
    _ = wave x z * (∫ w : V, g w*wave w (-z)) :=
      integral_const_mul (wave x z) (fun w : V => g w*wave w (-z))
    _ = wave x z * 𝓕 (g : V → ℂ) (-z) := by
      rw [Real.fourier_eq']
      congr 1
      apply integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
      change g w*wave w (-z) = wave w (-z)*g w
      exact mul_comm _ _
    _ = wave x z := by rw [hg,mul_one]

theorem integrable_translate_mul_wave (g : SchwartzMap V ℂ) (x z : V) :
    Integrable (fun y : V => g (x-y)*wave y z) := by
  have hmp := (volume : Measure V).measurePreserving_sub_left x
  have hem := (MeasurableEquiv.subLeft x).measurableEmbedding
  have hg := (hmp.integrable_comp_emb hem).mpr
    (g.integrable (μ := (volume : Measure V)))
  refine hg.norm.mono' ?_ (Filter.Eventually.of_forall fun y => ?_)
  · exact ((g.continuous.comp (continuous_const.sub continuous_id)).mul
      (continuous_wave z)).aestronglyMeasurable
  · simp only [norm_mul,wave_norm,mul_one,Function.comp_apply,le_refl]

/-- One Schwartz kernel reproduces every finite combination of the
characters whose physical positions belong to its passband. -/
theorem integral_reproduce_amplitude (g : SchwartzMap V ℂ) (x : V)
    (Z : I → V) (c : I → ℂ) (hg : ∀ i, 𝓕 (g : V → ℂ) (-Z i)=1) :
    (∫ y : V, g (x-y)*(∑ i, c i*wave y (Z i))) =
      ∑ i, c i*wave x (Z i) := by
  have hI (i : I) := (integrable_translate_mul_wave g x (Z i)).const_mul (c i)
  simp_rw [Finset.mul_sum,← mul_assoc, mul_comm (g (_-_)) (c _), mul_assoc]
  rw [integral_finset_sum _ fun i _ => hI i]
  apply Finset.sum_congr rfl
  intro i _
  exact (integral_const_mul (c i) (fun y : V => g (x-y)*wave y (Z i))).trans
    (congrArg (fun a => c i*a) (integral_reproduce_wave g x (Z i) (hg i)))

end ConditionalPowers.FourierSampling
