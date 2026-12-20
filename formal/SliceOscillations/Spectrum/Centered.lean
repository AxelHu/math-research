import SliceOscillations.Spectrum.Arithmetic

/-! Subtracting the angular mean removes precisely the constant
Fourier mode. Parseval gives the spectral expansion of the covariance
already identified from the observed cylinder counts. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Spectrum.Centered

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Residual Distribution
open scoped ComplexConjugate

def data (x : Torus) : ℂ := Correlation.centered x

def mode (i : ℤ) := fourierCoeff data i

def mass (i : ℤ) := ‖mode i‖ ^ 2

theorem split : data = width + fun _ => -(Angles.value id : ℂ) := by
  funext x
  rw [data,Correlation.centered,Pi.add_apply,width,Complex.ofReal_sub,sub_eq_add_neg]

theorem square : MemLp data 2 Residual.haar := by
  rw [split]
  exact (Coefficients.square signal).add (memLp_const _)

theorem zero : mode 0 = 0 := by
  unfold mode fourierCoeff
  simp only [neg_zero,fourier_zero,one_smul,data]
  rw [integral_complex_ofReal,Arithmetic.mean,ErgodicMean.mean,Balance.centered_zero,
    zero_div,Complex.ofReal_zero]

theorem off_zero {i : ℤ} (p : i ≠ 0) : mode i = fourierCoeff width i := by
  let c : ℂ := -(Angles.value id : ℂ)
  have a : Integrable width Residual.haar :=
    (Coefficients.square signal).integrable (by norm_num)
  have b : Integrable (fun _ : Torus => c) Residual.haar := integrable_const _
  have u : fourierCoeff (fun _ : Torus => c) i = 0 := by
    have e : (fun _ : Torus => c) = (fun x : Torus => c * fourier 0 x) :=
      funext fun _ => by rw [fourier_zero,mul_one]
    rw [e,fourierCoeff.const_mul,fourierCoeff_fourier,Pi.single_eq_of_ne p,mul_zero]
  rw [mode,split,fourierCoeff.add a b,Pi.add_apply]
  exact (congrArg (fourierCoeff width i + ·) u).trans (add_zero _)

theorem covariance (z : Torus) : Parseval.corr data z = (Correlation.cov z : ℂ) := by
  have eq (x : Torus) : conj (data x) * data (x+z) =
      ((Correlation.centered x * Correlation.centered (x+z) : ℝ) : ℂ) := by
    rw [data,data,Complex.conj_ofReal,Complex.ofReal_mul]
  unfold Parseval.corr
  simp_rw [eq]
  rw [integral_complex_ofReal,Arithmetic.mean]
  rfl

theorem expansion (z : Torus) :
    HasSum (fun i => (mass i : ℂ) * fourier i z) (Correlation.cov z : ℂ) := by
  rw [← covariance]
  exact Parseval.expansion square z

theorem total : HasSum mass (Correlation.cov 0) := by
  have h := Coefficients.mass square
  have eq : (∫ t, ‖data t‖ ^ 2 ∂Residual.haar) = Correlation.cov 0 := by
    rw [Arithmetic.mean]
    simp only [Correlation.cov,add_zero,data,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    simp only [sq]
  rw [← eq]
  exact h

end SliceOscillations.Spectrum.Centered
