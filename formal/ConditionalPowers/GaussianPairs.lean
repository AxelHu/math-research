import ConditionalPowers.QuadraticKernel
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Exact integration of Fourier character pairs against the
positive Gaussian measure on frequency space. -/
noncomputable section
namespace ConditionalPowers.GaussianPairs

open MeasureTheory
open scoped NNReal ENNReal ComplexConjugate RealInnerProductSpace FourierTransform
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

def wave (ξ u : V) : ℂ := Complex.exp ((↑(-2 * Real.pi * ⟪ξ,u⟫) : ℂ) * Complex.I)

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem wave_norm (ξ u : V) : ‖wave ξ u‖=1 :=
  Complex.norm_exp_ofReal_mul_I _

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem wave_pair (ξ u v : V) : wave ξ u * conj (wave ξ v) = wave ξ (u-v) := by
  rw [wave,wave,wave,← Complex.exp_conj,← Complex.exp_add]
  simp only [map_mul, Complex.conj_ofReal,Complex.conj_I,inner_sub_right]
  congr 1
  push_cast
  ring

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
def char (ξ : V) : Multiplicative V →* ℂ where
  toFun u := wave ξ (Multiplicative.toAdd u)
  map_one' := by simp [wave]
  map_mul' u v := by
    change wave ξ (Multiplicative.toAdd u + Multiplicative.toAdd v)
      = wave ξ (Multiplicative.toAdd u) * wave ξ (Multiplicative.toAdd v)
    simp only [wave,inner_add_right,←Complex.exp_add]
    congr 1
    push_cast
    ring

def weightNN (b : ℝ) (ξ : V) : ℝ≥0 := (Real.exp (-b * ‖ξ‖^2)).toNNReal

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
theorem measurable_weightNN (b : ℝ) : Measurable (weightNN b : V → ℝ≥0) := by
  unfold weightNN
  fun_prop

def weightedVolume (b : ℝ) : Measure V :=
  volume.withDensity fun ξ => (weightNN b ξ : ℝ≥0∞)

/-- On weighting by the Gaussian density the pair integral is the
ordinary Fourier transform at the difference of the two labels. -/
theorem integral_wave_pair (b : ℝ) (u v : V) :
    (∫ ξ, wave ξ u * conj (wave ξ v) ∂weightedVolume b) =
      𝓕 (fun ξ : V => (Real.exp (-b * ‖ξ‖^2) : ℂ)) (u-v) := by
  rw [weightedVolume,integral_withDensity_eq_integral_smul (measurable_weightNN b),Real.fourier_eq']
  congr 1
  funext ξ
  rw [wave_pair]
  change ((weightNN b ξ : ℝ) : ℂ) * wave ξ (u-v) =
    wave ξ (u-v) * (Real.exp (-b * ‖ξ‖^2) : ℂ)
  rw [weightNN,Real.coe_toNNReal _ (Real.exp_nonneg _),mul_comm]

theorem integrable_pair {b : ℝ} (hb : 0<b) (u v : V) :
    Integrable (fun ξ => wave ξ u*conj (wave ξ v)) (weightedVolume b) := by
  rw [weightedVolume, integrable_withDensity_iff_integrable_smul (measurable_weightNN b)]
  refine (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
      (show 0<(b:ℂ).re by simpa using hb) (-(2:ℂ)*Real.pi*Complex.I) (u-v)).congr
      (Filter.Eventually.of_forall fun ξ => ?_)
  dsimp only
  rw [wave_pair]
  change _ = ((weightNN b ξ : ℝ) : ℂ) * wave ξ (u-v)
  rw [weightNN,Real.coe_toNNReal _ (Real.exp_nonneg _),wave,Complex.ofReal_exp,← Complex.exp_add,
    real_inner_comm (u-v) ξ]
  congr 1
  push_cast
  ring

end ConditionalPowers.GaussianPairs
