import PeakFlat.PositiveGaussianForm
import PeakFlat.ArrayGaussianCovariance
import PeakFlat.L1BandComparison
import Mathlib.Tactic

/-! The matching Gaussian of the actual array has a positive inverse
on every fixed ball, uniformly under the covariance bounds; an explicit
symbol comparison transfers it to the signed low-pass approximation. -/
noncomputable section
namespace PeakFlat.CentralArrayGaussian
open MeasureTheory Measure Module Complex CenteredTaylor ActualArray ActualFourierLaw
  ArrayGaussianCovariance AnisotropicGaussian PositiveGaussianForm L1BandComparison SignedFourierTransport
open scoped RealInnerProductSpace FourierTransform

variable {V W I : Type*} [Fintype I]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [CompleteSpace W]
  [MeasurableSpace W] [BorelSpace W]

def arrayGaussianSymbol (ν : Measure V) (L : I→V→L[ℝ] W) (ξ : W) : ℂ :=
  Complex.ofReal (Real.exp (-(∑ i,phaseVariance ν ((L i).adjoint ξ))/2))

def centralLower (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W]
    (a B R : ℝ) : ℝ :=
  (Real.sqrt B^finrank ℝ W)⁻¹ *
    Real.pi^((finrank ℝ W:ℝ)/2)*Real.exp (-Real.pi^2*((Real.sqrt a)⁻¹*R)^2)

omit [FiniteDimensional ℝ W] [CompleteSpace W] [MeasurableSpace W] [BorelSpace W] in
theorem centralLower_pos {a B R : ℝ} (hB : 0<B) : 0<centralLower W a B R := by
  unfold centralLower
  positivity

theorem arrayGaussian_density_lower (ν : Measure V) (hMom : MemLp id 2 ν)
    (L : I→V→L[ℝ] W) {a B R : ℝ} (ha : 0<a)
    (hLo : ∀ ξ,a*‖ξ‖^2 ≤ inner ℝ (gaussianCovariance ν L ξ) ξ)
    (hHi : ∀ ξ,inner ℝ (gaussianCovariance ν L ξ) ξ ≤ B*‖ξ‖^2)
    (y : W) (hy : ‖y‖≤R) :
    centralLower W a B R≤((𝓕 (arrayGaussianSymbol ν L)) y).re := by
  obtain ⟨T,hT,hInv,hDet⟩ := positive_form_root (gaussianCovariance ν L)
    (gaussianCovariance_symmetric ν hMom L) ha hLo hHi
  have H : arrayGaussianSymbol ν L=(fun ξ=>gaussian (T ξ)) := by
    funext ξ
    unfold arrayGaussianSymbol gaussian
    have hExp : -(∑ i,phaseVariance ν ((L i).adjoint ξ))/2=-‖T ξ‖^2 := by
      rw [hT,gaussianCovariance_quadratic ν hMom]
      ring
    rw [hExp,Complex.ofReal_exp,Complex.ofReal_neg,Complex.ofReal_pow]
  rw [H]
  exact gaussian_fourier_comp_lower T y (by positivity) hy hInv hDet

theorem arrayGaussian_symbol_integrable (ν : Measure V) (hMom : MemLp id 2 ν)
    (L : I→V→L[ℝ] W) {a : ℝ} (ha : 0<a)
    (hLo : ∀ ξ,a*‖ξ‖^2 ≤ inner ℝ (gaussianCovariance ν L ξ) ξ) :
    Integrable (arrayGaussianSymbol ν L) := by
  have hi := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V:=W) (b:=(a:ℂ)) (by simpa using ha) 0 (0:W)
  have hG : Continuous (arrayGaussianSymbol ν L) := by
    have E : arrayGaussianSymbol ν L=
        (fun ξ=>Complex.ofReal (Real.exp (-inner ℝ (gaussianCovariance ν L ξ) ξ))) := by
      funext ξ
      unfold arrayGaussianSymbol
      rw [gaussianCovariance_quadratic ν hMom]
      congr 2
      ring
    rw [E]
    fun_prop
  refine hi.norm.mono' hG.aestronglyMeasurable ?_
  apply ae_of_all
  intro ξ
  simp only [arrayGaussianSymbol,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),
    zero_mul,add_zero,Complex.norm_exp,Complex.neg_re,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,←Complex.ofReal_pow]
  apply Real.exp_le_exp.mpr
  have hh := hLo ξ
  rw [gaussianCovariance_quadratic ν hMom] at hh
  linarith only [hh]

theorem actual_signed_band_central_lower (ν : Measure V) [IsProbabilityMeasure ν]
    (hMom : MemLp id 2 ν) (L : I→V→L[ℝ] W)
    (χ : W→ℂ) (hχ : Integrable χ) {a B R ε : ℝ} (ha : 0<a)
    (hLo : ∀ ξ,a*‖ξ‖^2 ≤ inner ℝ (gaussianCovariance ν L ξ) ξ)
    (hHi : ∀ ξ,inner ℝ (gaussianCovariance ν L ξ) ξ ≤ B*‖ξ‖^2)
    (hErr : (∫ ξ,‖χ ξ*fourier (arrayLaw ν L) ξ-arrayGaussianSymbol ν L ξ‖)≤ε) :
    ∀ y : W,‖y‖≤R → centralLower W a B R-ε≤(band χ (arrayLaw ν L) y).re :=
  band_positive_from_symbol_comparison χ hχ (arrayLaw ν L) (arrayGaussianSymbol ν L)
    (arrayGaussian_symbol_integrable ν hMom L ha hLo) {y | ‖y‖≤R}
    (fun y hy=>arrayGaussian_density_lower ν hMom L ha hLo hHi y hy) hErr

#print axioms actual_signed_band_central_lower
end PeakFlat.CentralArrayGaussian
