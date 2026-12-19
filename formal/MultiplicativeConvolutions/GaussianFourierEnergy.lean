import MultiplicativeConvolutions.NormSquareFourier
import Mathlib.MeasureTheory.Integral.Prod

/-! Weighted Fourier energy of an arbitrary finite real-inner-product
law, using the physical Gaussian of the difference of two samples. -/
noncomputable section
namespace MultiplicativeConvolutions.GaussianFourierEnergy
open Set Filter MeasureTheory Complex
open MultiplicativeConvolutions.FairCoinFourier
open MultiplicativeConvolutions.NormSquareFourier
open scoped RealInnerProductSpace FourierTransform ComplexConjugate

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

def cgauss (b : ℝ) (ξ : V) : ℂ := Complex.exp (-(b:ℂ)*(‖ξ‖:ℂ)^2)
def ckernel (b : ℝ) (ξ : V) (xy : V×V) : ℂ :=
  cgauss b ξ*phase ⟪ξ,xy.1-xy.2⟫

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem continuous_cgauss (b : ℝ) : Continuous (cgauss (V:=V) b) := by
  exact Complex.continuous_exp.comp
    (continuous_const.mul ((Complex.continuous_ofReal.comp continuous_norm).pow 2))

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem continuous_ckernel (b : ℝ) :
    Continuous (fun p : V×(V×V)=>ckernel b p.1 p.2) :=
  ((continuous_cgauss b).comp continuous_fst).mul (continuous_phase.comp
    (continuous_fst.inner ((continuous_fst.comp continuous_snd).sub (continuous_snd.comp continuous_snd))))

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem norm_ckernel (b : ℝ) (ξ : V) (xy : V×V) :
    ‖ckernel b ξ xy‖=‖cgauss b ξ‖ := by
  rw [ckernel,norm_mul,phase_norm,mul_one]

theorem cgauss_integrable {b : ℝ} (hb : 0<b) : Integrable (cgauss (V:=V) b) := by
  have hc : 0<(b:ℂ).re := by simpa using hb
  simpa only [cgauss,zero_mul,add_zero] using
    (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add hc 0 (0:V))

theorem gaussian_character_integral {b : ℝ} (hb : 0<b) (x y : V) :
    (∫ ξ,ckernel b ξ (x,y)) =
      (Real.pi / (b:ℂ))^(Module.finrank ℝ V / 2 : ℂ)*
        Complex.exp (-(Real.pi:ℂ)^2*(‖x-y‖:ℂ)^2/(b:ℂ)) := by
  have hB : 0<(b:ℂ).re := by simpa using hb
  have H := fourier_gaussian_innerProductSpace (V:=V) hB (y-x)
  rw [Real.fourier_eq'] at H
  rw [norm_sub_rev y x] at H
  refine Eq.trans ?_ H
  apply integral_congr_ae
  filter_upwards [] with ξ
  simp only [ckernel,cgauss,phase,smul_eq_mul]
  rw [mul_comm]
  congr 3
  push_cast
  rw [←neg_sub,inner_neg_right,Complex.ofReal_neg]
  ring

theorem gaussian_energy_eq {b : ℝ} (hb : 0<b) (μ : Measure V) [IsFiniteMeasure μ] :
    (∫ ξ,cgauss b ξ*(↑(‖charFun μ ξ‖^2:ℝ):ℂ)) =
      ∫ p : V×V,(Real.pi / (b:ℂ))^(Module.finrank ℝ V / 2 : ℂ)*
        Complex.exp (-(Real.pi:ℂ)^2*(‖p.1-p.2‖:ℂ)^2/(b:ℂ)) ∂(μ.prod μ) := by
  have hK : Integrable (Function.uncurry (ckernel (V:=V) b)) (volume.prod (μ.prod μ)) :=
    ((cgauss_integrable hb).norm.comp_fst (μ.prod μ)).mono'
      (continuous_ckernel b).aestronglyMeasurable
      (Filter.Eventually.of_forall (fun p=>(norm_ckernel b p.1 p.2).le))
  calc
    _ = ∫ ξ,∫ p,ckernel b ξ p ∂(μ.prod μ) := by
      apply integral_congr_ae
      filter_upwards [] with ξ
      have hKi : Integrable (ckernel b ξ) (μ.prod μ) :=
        Integrable.of_bound ((continuous_ckernel b).comp
          (continuous_const.prodMk continuous_id)).aestronglyMeasurable
          ‖cgauss b ξ‖ (Filter.Eventually.of_forall (fun p=>(norm_ckernel b ξ p).le))
      rw [ofReal_sq_charFun,integral_prod _ hKi]
      calc
        _ = ∫ x,cgauss b ξ*(∫ y,phase ⟪ξ,x-y⟫ ∂μ) ∂μ := (integral_const_mul _ _).symm
        _ = _ := integral_congr_ae (Filter.Eventually.of_forall fun x=>(integral_const_mul _ _).symm)
    _ = ∫ p,∫ ξ,ckernel b ξ p ∂volume ∂(μ.prod μ) := integral_integral_swap hK
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with p
      exact gaussian_character_integral hb p.1 p.2

end MultiplicativeConvolutions.GaussianFourierEnergy
