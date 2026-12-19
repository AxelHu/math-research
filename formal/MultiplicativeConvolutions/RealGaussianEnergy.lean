import MultiplicativeConvolutions.GaussianFourierEnergy
import MultiplicativeConvolutions.SmallBallGaussian
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion

/-! Real nonnegative energy identity and its restriction to Fourier balls. -/
noncomputable section
namespace MultiplicativeConvolutions.RealGaussianEnergy
open MeasureTheory Set Metric Complex Filter
open MultiplicativeConvolutions.FairCoinFourier
open MultiplicativeConvolutions.NormSquareFourier
open MultiplicativeConvolutions.GaussianFourierEnergy
open MultiplicativeConvolutions.SmallBallGaussian
open scoped RealInnerProductSpace ENNReal

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

theorem continuous_actual_charFun (μ : Measure V) [IsFiniteMeasure μ] :
    Continuous (NormSquareFourier.charFun μ) := by
  have E : NormSquareFourier.charFun μ=(fun ξ : V=>MeasureTheory.charFun μ ((2*Real.pi)•ξ)) := by
    funext ξ
    unfold NormSquareFourier.charFun
    rw [MeasureTheory.charFun_apply]
    apply integral_congr_ae
    filter_upwards [] with x
    rw [real_inner_smul_right,real_inner_comm x ξ]
    unfold phase
    ring_nf
  rw [E]
  exact MeasureTheory.continuous_charFun.comp (continuous_const.smul continuous_id)

def gaussianWeight (b : ℝ) (ξ : V) : ℝ := Real.exp (-b*‖ξ‖^2)
def gaussianPref (V : Type*) [AddCommGroup V] [Module ℝ V] (b : ℝ) : ℝ :=
  (Real.pi/b)^(Module.finrank ℝ V/2 : ℝ)
def physicalWeight (b : ℝ) (p : V×V) : ℝ :=
  Real.exp (-Real.pi^2*‖p.1-p.2‖^2/b)

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem continuous_gaussianWeight (b : ℝ) : Continuous (gaussianWeight (V:=V) b) :=
  Real.continuous_exp.comp (continuous_const.mul (continuous_norm.pow 2))

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem continuous_physicalWeight (b : ℝ) : Continuous (physicalWeight (V:=V) b) :=
  Real.continuous_exp.comp ((continuous_const.mul ((continuous_fst.sub continuous_snd).norm.pow 2)).div_const _)

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem cgauss_eq (b : ℝ) (ξ : V) :
    cgauss b ξ=(gaussianWeight b ξ:ℂ) := by
  simp only [cgauss,gaussianWeight,Complex.ofReal_exp,Complex.ofReal_mul,Complex.ofReal_neg,Complex.ofReal_pow]

theorem gaussian_energy_real {b : ℝ} (hb : 0<b) (μ : Measure V) [IsFiniteMeasure μ] :
    (∫ ξ,gaussianWeight b ξ*‖NormSquareFourier.charFun μ ξ‖^2) =
      ∫ p : V×V,gaussianPref V b*physicalWeight b p ∂(μ.prod μ) := by
  have H := gaussian_energy_eq hb μ
  have hK (p : V×V) :
      (Real.pi/(b:ℂ))^(Module.finrank ℝ V/2 : ℂ) *
        Complex.exp (-(Real.pi:ℂ)^2*(‖p.1-p.2‖:ℂ)^2/(b:ℂ)) =
      ((gaussianPref V b*physicalWeight b p:ℝ):ℂ) := by
    have hpos : 0≤Real.pi/b := by positivity
    simp only [gaussianPref,physicalWeight,Complex.ofReal_mul,Complex.ofReal_cpow hpos,
      Complex.ofReal_div,Complex.ofReal_exp,Complex.ofReal_pow,Complex.ofReal_neg,
      Complex.ofReal_natCast,Complex.ofReal_ofNat]
  simp_rw [hK,cgauss_eq,←Complex.ofReal_mul,integral_complex_ofReal] at H
  exact Complex.ofReal_inj.mp H

theorem gaussian_energy_nn {b : ℝ} (hb : 0<b) (μ : Measure V) [IsFiniteMeasure μ] :
    (∫⁻ ξ,ENNReal.ofReal (gaussianWeight b ξ*‖NormSquareFourier.charFun μ ξ‖^2)) =
      ∫⁻ p : V×V,ENNReal.ofReal (gaussianPref V b*physicalWeight b p) ∂(μ.prod μ) := by
  have hWI : Integrable (gaussianWeight (V:=V) b) := by
    have H := (cgauss_integrable (V:=V) hb).norm
    refine H.congr (Eventually.of_forall fun ξ=>?_ )
    change ‖cgauss b ξ‖=gaussianWeight b ξ
    rw [cgauss_eq,Complex.norm_real,Real.norm_eq_abs,gaussianWeight,abs_of_pos (Real.exp_pos _)]
  have hpref : 0≤gaussianPref V b := by unfold gaussianPref; positivity
  have hleft : Integrable (fun ξ=>gaussianWeight b ξ*‖NormSquareFourier.charFun μ ξ‖^2) :=
    (hWI.mul_const ((μ.real univ)^2)).mono'
      ((continuous_gaussianWeight b).mul ((continuous_actual_charFun μ).norm.pow 2)).aestronglyMeasurable
      (Eventually.of_forall (fun ξ=>by
        rw [gaussianWeight,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) (charFun_norm_le μ ξ) _) (Real.exp_pos _).le))
  have hright : Integrable (fun p : V×V=>gaussianPref V b*physicalWeight b p) (μ.prod μ) :=
    Integrable.of_bound
      (continuous_const.mul (continuous_physicalWeight b)).aestronglyMeasurable _
      (Eventually.of_forall (fun p=>by
        have h : physicalWeight b p≤1 := Real.exp_le_one_iff.mpr (by exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (sq_nonneg _)) hb.le)
        rw [physicalWeight,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hpref (Real.exp_pos _).le)]
        exact mul_le_of_le_one_right hpref h))
  rw [←ofReal_integral_eq_lintegral_ofReal hleft
    (Eventually.of_forall (fun _=>mul_nonneg (Real.exp_pos _).le (sq_nonneg _))),
    ←ofReal_integral_eq_lintegral_ofReal hright
      (Eventually.of_forall (fun _=>mul_nonneg hpref (Real.exp_pos _).le)),gaussian_energy_real hb μ]

end MultiplicativeConvolutions.RealGaussianEnergy
