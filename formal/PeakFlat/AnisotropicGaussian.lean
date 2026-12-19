import PeakFlat.FourierWeightedWindow
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic

/-! Gaussian inverse on an arbitrary invertible ellipsoid, with the
actual Haar/Fourier normalizations used in the signed window. -/
noncomputable section
namespace PeakFlat.AnisotropicGaussian
open MeasureTheory Measure Module Complex
open scoped FourierTransform RealInnerProductSpace
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

def gaussian (x : V) : ℂ := Complex.exp (-(‖x‖:ℂ)^2)

theorem gaussian_fourier (y : V) :
    (𝓕 (gaussian : V→ℂ)) y =
      Complex.ofReal ((Real.pi)^((finrank ℝ V:ℝ)/2) *
        Real.exp (-Real.pi^2*‖y‖^2)) := by
  have H := fourier_gaussian_innerProductSpace (b:=(1:ℂ)) (by norm_num) y
  have hPi : 0≤Real.pi := Real.pi_nonneg
  rw [Complex.ofReal_mul,Complex.ofReal_exp,Complex.ofReal_cpow hPi]
  simpa only [gaussian,neg_one_mul,div_one,Complex.ofReal_div,Complex.ofReal_natCast,
    Complex.ofReal_ofNat,Complex.ofReal_mul,Complex.ofReal_neg,Complex.ofReal_pow] using H

theorem gaussian_fourier_comp_equiv (L : V≃L[ℝ] V) (y : V) :
    (𝓕 (fun x=>gaussian (L x))) y =
      |(LinearMap.det L.toLinearEquiv.toLinearMap)⁻¹| •
        (𝓕 (gaussian : V→ℂ)) ((L.symm : V→L[ℝ] V).adjoint y) := by
  let A : V→L[ℝ] V := L.symm
  let v := A.adjoint y
  let F (x : V) : ℂ := Complex.exp ((↑(-2*Real.pi*inner ℝ x v):ℂ)*Complex.I) • gaussian x
  have hF : Continuous F := by unfold F gaussian; fun_prop
  have hL : Measurable L := L.continuous.measurable
  have hdet : LinearMap.det L.toLinearEquiv.toLinearMap ≠ 0 := L.toLinearEquiv.isUnit_det'.ne_zero
  have hH : Measure.map L (volume : Measure V) =
      ENNReal.ofReal |(LinearMap.det L.toLinearEquiv.toLinearMap)⁻¹| • volume :=
    map_linearMap_addHaar_eq_smul_addHaar volume hdet
  have hInner (x : V) : inner ℝ (L x) v=inner ℝ x y := by
    change inner ℝ (L x) (A.adjoint y)=inner ℝ x y
    rw [A.adjoint_inner_right,show A (L x)=x from L.symm_apply_apply x]
  have hInt : ∫ x,F (L x) = |(LinearMap.det L.toLinearEquiv.toLinearMap)⁻¹| • ∫ x,F x := by
    rw [←integral_map hL.aemeasurable hF.aestronglyMeasurable,hH,integral_smul_measure,
      ENNReal.toReal_ofReal (abs_nonneg _)]
    rfl
  rw [Real.fourier_eq',Real.fourier_eq']
  calc
    _ = ∫ x,F (L x) := by
      apply integral_congr_ae
      exact ae_of_all _ (fun x=>by simp only [F,hInner])
    _ = _ := hInt

theorem gaussian_fourier_comp_lower (L : V≃L[ℝ] V) (y : V) {R B D : ℝ}
    (hB : 0≤B)
    (hy : ‖y‖≤R) (hL : ‖(L.symm : V→L[ℝ] V).adjoint‖≤B)
    (hDet : |LinearMap.det L.toLinearEquiv.toLinearMap|≤D) :
    D⁻¹*Real.pi^((finrank ℝ V:ℝ)/2)*Real.exp (-Real.pi^2*(B*R)^2) ≤
      ((𝓕 (fun x=>gaussian (L x))) y).re := by
  rw [gaussian_fourier_comp_equiv,gaussian_fourier,Complex.real_smul,Complex.mul_re]
  simp only [Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  have ht : ‖(L.symm : V→L[ℝ] V).adjoint y‖≤B*R := by
    exact ((L.symm : V→L[ℝ] V).adjoint.le_opNorm y).trans
      (mul_le_mul hL hy (norm_nonneg _) hB)
  have hE : Real.exp (-Real.pi^2*(B*R)^2)≤
      Real.exp (-Real.pi^2*‖(L.symm : V→L[ℝ] V).adjoint y‖^2) := by
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonpos_left (pow_le_pow_left₀ (norm_nonneg _) ht _)
      (neg_nonpos.mpr (sq_nonneg _))
  have hd : D⁻¹≤|(LinearMap.det L.toLinearEquiv.toLinearMap)⁻¹| := by
    rw [abs_inv]
    exact inv_anti₀ (abs_pos.mpr L.toLinearEquiv.isUnit_det'.ne_zero) hDet
  rw [mul_assoc]
  exact mul_le_mul hd (mul_le_mul_of_nonneg_left hE (by positivity)) (by positivity) (abs_nonneg _)

#print axioms gaussian_fourier_comp_lower
end PeakFlat.AnisotropicGaussian
