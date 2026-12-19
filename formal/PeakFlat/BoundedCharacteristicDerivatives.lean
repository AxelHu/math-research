import PeakFlat.ActualArray
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.Tactic

/-! Derivatives of the characteristic function of a bounded actual law
grow at most like the corresponding powers of its support radius. The
estimate is valid at every frequency and carries to each array factor. -/
noncomputable section
namespace PeakFlat.BoundedCharacteristicDerivatives
open MeasureTheory Measure Set Finset Complex Module
open LowPassSchwartz ActualFourierLaw ActualArray
open scoped RealInnerProductSpace ENNReal

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W]

private theorem memLp_id_of_bounded
    (ν : Measure V) [IsFiniteMeasure ν] {R : ℝ} (hν : ∀ᵐ x ∂ν,‖x‖≤R) (n : ℕ) :
    MemLp id n ν :=
  (memLp_const R).mono' continuous_id.aestronglyMeasurable hν

theorem fourier_smooth_of_bounded (ν : Measure V) [IsFiniteMeasure ν]
    {R : ℝ} (hν : ∀ᵐ x ∂ν,‖x‖≤R) :
    ContDiff ℝ (↑(⊤ : ENat) : WithTop ENat) (fourier ν) :=
  (contDiff_charFun' (fun n=>memLp_id_of_bounded ν hν n)).comp (contDiff_const.smul contDiff_id)

theorem charFun_iterated_derivative_le (ν : Measure V) [IsProbabilityMeasure ν]
    {R : ℝ} (hR : 0≤R) (hν : ∀ᵐ x ∂ν,‖x‖≤R) (n : ℕ) (ξ : V) :
    ‖iteratedFDeriv ℝ n (charFun ν) ξ‖≤R^n := by
  refine ContinuousMultilinearMap.opNorm_le_bound (pow_nonneg hR _) (fun v=>?_ )
  rw [iteratedFDeriv_charFun (memLp_id_of_bounded ν hν n) v,norm_mul,norm_pow,Complex.norm_I,one_pow,
    one_mul]
  rw [←mul_one (R^n*(∏ i,‖v i‖)),←probReal_univ (μ:=ν)]
  apply norm_integral_le_of_norm_le_const
  filter_upwards [hν] with x hx
  have hE : ‖Complex.exp ((↑(inner ℝ x ξ):ℂ)*Complex.I)‖=1 := by
    simp [Complex.norm_exp]
  rw [norm_mul,hE,mul_one,Complex.norm_real,norm_prod]
  calc
    _ ≤ ∏ i,R*‖v i‖ := Finset.prod_le_prod (fun _ _=>norm_nonneg _) (fun i _=>by
      rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm x (v i)).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _)))
    _ = R^n*(∏ i,‖v i‖) := by rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

theorem fourier_iterated_derivative_le (ν : Measure V) [IsProbabilityMeasure ν]
    {R : ℝ} (hR : 0≤R) (hν : ∀ᵐ x ∂ν,‖x‖≤R) (n : ℕ) (ξ : V) :
    ‖iteratedFDeriv ℝ n (fourier ν) ξ‖≤(2*Real.pi*R)^n := by
  unfold ActualFourierLaw.fourier
  rw [iteratedFDeriv_comp_const_smul _ (contDiff_charFun (memLp_id_of_bounded ν hν n))]
  change ‖(2*Real.pi)^n • iteratedFDeriv ℝ n (charFun ν) ((2*Real.pi) • ξ)‖≤_
  rw [norm_smul,Real.norm_of_nonneg (by positivity : 0≤(2*Real.pi)^n)]
  calc
    _ ≤ (2*Real.pi)^n*R^n := mul_le_mul_of_nonneg_left
      (charFun_iterated_derivative_le ν hR hν n _) (by positivity)
    _ = _ := (mul_pow _ _ _).symm

theorem array_factor_derivative_bound (ν : Measure V) [IsProbabilityMeasure ν]
    {R : ℝ} (hR : 0≤R) (hν : ∀ᵐ x ∂ν,‖x‖≤R) (L : V→L[ℝ] W) (n : ℕ) (u : W) :
    ‖iteratedFDeriv ℝ n (fun ξ=>fourier ν (L.adjoint ξ)) u‖≤(2*Real.pi*(‖L‖*R))^n := by
  let μ := ν.map L
  have hl : Measurable L := L.continuous.measurable
  letI : IsProbabilityMeasure μ := isProbabilityMeasure_map hl.aemeasurable
  have hμ : ∀ᵐ x ∂μ,‖x‖≤‖L‖*R := by
    change ∀ᵐ x ∂(ν.map L),‖x‖≤‖L‖*R
    rw [ae_map_iff hl.aemeasurable (measurableSet_le continuous_norm.measurable measurable_const)]
    exact hν.mono (fun x hx=>(L.le_opNorm x).trans (mul_le_mul_of_nonneg_left hx (norm_nonneg _)))
  have hEq : (fun ξ=>fourier ν (L.adjoint ξ))=fourier μ := by
    funext ξ
    rw [fourier_eq_integral,fourier_eq_integral,integral_map hl.aemeasurable
      (phase_measurable ξ).aestronglyMeasurable]
    apply integral_congr_ae
    exact ae_of_all _ (fun x=>by simp only [phase,L.adjoint_inner_right])
  rw [hEq]
  exact fourier_iterated_derivative_le μ (mul_nonneg (norm_nonneg _) hR) hμ n u

#print axioms fourier_iterated_derivative_le
#print axioms array_factor_derivative_bound
end PeakFlat.BoundedCharacteristicDerivatives
