import PeakFlat.CenteredTaylor
import Mathlib.Probability.Moments.CovarianceBilin
import Mathlib.Tactic

/-! The Gaussian comparison symbol of the actual independent array is
the quadratic form of a concrete continuous covariance operator. -/
noncomputable section
namespace PeakFlat.ArrayGaussianCovariance
open Module MeasureTheory Measure ProbabilityTheory CenteredTaylor
open scoped RealInnerProductSpace ENNReal

variable {V W I : Type*} [Fintype I]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]

def covariancePart (ν : Measure V) (L : V→L[ℝ] W) : W→L[ℝ] W :=
  L.comp ((covarianceOperator ν).comp L.adjoint)

def gaussianCovariance (ν : Measure V) (L : I→V→L[ℝ] W) : W→L[ℝ] W :=
  ((2*Real.pi)^2/2) • ∑ i,covariancePart ν (L i)

theorem covariancePart_inner (ν : Measure V) (hν : MemLp id 2 ν)
    (L : V→L[ℝ] W) (x y : W) :
    inner ℝ (covariancePart ν L x) y =
      ∫ z,inner ℝ (L.adjoint x) z*inner ℝ (L.adjoint y) z ∂ν := by
  change inner ℝ (L (covarianceOperator ν (L.adjoint x))) y=_
  rw [←L.adjoint_inner_right,covarianceOperator_inner hν]

theorem covariancePart_symmetric (ν : Measure V) (hν : MemLp id 2 ν)
    (L : V→L[ℝ] W) : (covariancePart ν L).toLinearMap.IsSymmetric := by
  intro x y
  change inner ℝ (covariancePart ν L x) y = inner ℝ x (covariancePart ν L y)
  rw [real_inner_comm (covariancePart ν L y) x,covariancePart_inner ν hν,covariancePart_inner ν hν]
  apply integral_congr_ae
  exact ae_of_all _ (fun z=>mul_comm _ _)

theorem gaussianCovariance_symmetric (ν : Measure V) (hν : MemLp id 2 ν)
    (L : I→V→L[ℝ] W) : (gaussianCovariance ν L).toLinearMap.IsSymmetric := by
  intro x y
  change inner ℝ (gaussianCovariance ν L x) y = inner ℝ x (gaussianCovariance ν L y)
  simp only [gaussianCovariance,ContinuousLinearMap.smul_apply,ContinuousLinearMap.sum_apply,
    real_inner_smul_left,real_inner_smul_right,sum_inner,inner_sum]
  congr 1
  exact Finset.sum_congr rfl (fun i _=>covariancePart_symmetric ν hν (L i) x y)

theorem phaseVariance_eq_uncentered_covariance (ν : Measure V) (hν : MemLp id 2 ν) (u : V) :
    phaseVariance ν u=(2*Real.pi)^2*inner ℝ (covarianceOperator ν u) u := by
  rw [phaseVariance,covarianceOperator_inner hν]
  have E (z : V) : (phaseArg u z)^2=(2*Real.pi)^2*(inner ℝ u z*inner ℝ u z) := by
    unfold phaseArg
    rw [real_inner_comm z u]
    ring
  simp_rw [E]
  exact integral_const_mul _ _

theorem gaussianCovariance_quadratic (ν : Measure V) (hν : MemLp id 2 ν)
    (L : I→V→L[ℝ] W) (x : W) :
    inner ℝ (gaussianCovariance ν L x) x=(∑ i,phaseVariance ν ((L i).adjoint x))/2 := by
  simp only [gaussianCovariance,ContinuousLinearMap.smul_apply,ContinuousLinearMap.sum_apply,
    real_inner_smul_left,sum_inner,phaseVariance_eq_uncentered_covariance ν hν]
  have E (i : I) : inner ℝ (covariancePart ν (L i) x) x=
      inner ℝ (covarianceOperator ν ((L i).adjoint x)) ((L i).adjoint x) := by
    change inner ℝ ((L i) (covarianceOperator ν ((L i).adjoint x))) x=_
    rw [(L i).adjoint_inner_right]
  simp only [E,←Finset.mul_sum]
  ring


section Uniform
open FourierQuadratic

variable [Nontrivial V] [FiniteDimensional ℝ V]

omit [CompleteSpace V] [Nontrivial V] [FiniteDimensional ℝ V] in
theorem phaseVariance_upper_bound (ν : Measure V) [IsProbabilityMeasure ν]
    {R : ℝ} (hν : ∀ᵐ x ∂ν,‖x‖≤R) (u : V) :
    phaseVariance ν u≤(2*Real.pi)^2*R^2*‖u‖^2 := by
  have H (x : V) : (phaseArg u x)^2=(2*Real.pi)^2*(inner ℝ x u)^2 := by
    simp only [phaseArg,mul_pow]
  have I : Integrable (fun x=>(phaseArg u x)^2) ν := by
    simpa only [H] using (quadraticMass_integrable ν hν u).const_mul ((2*Real.pi)^2)
  have h := integral_mono_ae I (integrable_const ((2*Real.pi)^2*R^2*‖u‖^2)) ?_
  · simpa only [phaseVariance,integral_const,probReal_univ,one_smul] using h
  · filter_upwards [hν] with x hx
    have hAbs := (abs_real_inner_le_norm x u).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))
    rw [H,←sq_abs (inner ℝ x u)]
    calc
      _ ≤ (2*Real.pi)^2*(R*‖u‖)^2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (abs_nonneg _) hAbs _) (sq_nonneg _)
      _ = _ := by ring

theorem gaussianCovariance_uniform_bounds (ν : Measure V) [IsProbabilityMeasure ν]
    (hSpan : Submodule.span ℝ ν.support=⊤)
    {R : ℝ} (hν : ∀ᵐ x ∂ν,‖x‖≤R)
    (hMom : MemLp id 2 ν) {A D : ℝ} (hA : 0<A) :
    ∃ c : ℝ,0<c ∧ ∀ (L : I→V→L[ℝ] W),
      (∀ u,A*‖u‖^2≤∑ i,‖(L i).adjoint u‖^2) →
      (∀ u,∑ i,‖(L i).adjoint u‖^2≤D*‖u‖^2) →
      ∀ u,c*‖u‖^2≤ inner ℝ (gaussianCovariance ν L u) u ∧
        inner ℝ (gaussianCovariance ν L u) u≤((2*Real.pi)^2/2*R^2*D)*‖u‖^2 := by
  obtain ⟨q,hq,hQ⟩ := quadraticMass_uniform ν hSpan hν
  let p := (2*Real.pi)^2
  have hp : 0<p := by positivity
  have cpos : 0<p/2*q*A := by positivity
  refine ⟨p/2*q*A,cpos,fun L hL hU u=>?_⟩
  rw [gaussianCovariance_quadratic ν hMom]
  have he (z : V) : phaseVariance ν z=p*quadraticMass ν z := by
    unfold phaseVariance quadraticMass
    have Hz (x : V) : (phaseArg z x)^2=p*(inner ℝ x z)^2 := by
      unfold phaseArg p
      rw [mul_pow]
    simp_rw [Hz]
    exact integral_const_mul (μ:=ν) p (fun x=> (inner ℝ x z)^2)
  have hLow : ∑ i,p*q*‖(L i).adjoint u‖^2≤∑ i,phaseVariance ν ((L i).adjoint u) :=
    Finset.sum_le_sum fun i _=>by
      rw [he,mul_assoc]
      exact mul_le_mul_of_nonneg_left (hQ _) hp.le
  have hHigh : ∑ i,phaseVariance ν ((L i).adjoint u)≤∑ i,p*R^2*‖(L i).adjoint u‖^2 :=
    Finset.sum_le_sum (fun i _=>phaseVariance_upper_bound ν hν _)
  rw [←Finset.mul_sum] at hLow hHigh
  have h₁ := mul_le_mul_of_nonneg_left (hL u) (mul_nonneg hp.le hq.le)
  have h₂ := mul_le_mul_of_nonneg_left (hU u) (mul_nonneg hp.le (sq_nonneg R))
  constructor
  · calc
      _ = p*q*(A*‖u‖^2)/2 := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (h₁.trans hLow) (by norm_num)
  · calc
      _ ≤ p*R^2*(D*‖u‖^2)/2 := div_le_div_of_nonneg_right (hHigh.trans h₂) (by norm_num)
      _ = _ := by dsimp [p]; ring
end Uniform

#print axioms gaussianCovariance_quadratic
#print axioms gaussianCovariance_symmetric
end PeakFlat.ArrayGaussianCovariance
