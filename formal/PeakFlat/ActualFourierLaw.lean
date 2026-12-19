import PeakFlat.LowPassSchwartz
import PeakFlat.FrequentPeaks
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic

/-! The paper's Fourier normalization, genuine affine pushforwards and
convolutions of probability measures. -/
noncomputable section
namespace PeakFlat.ActualFourierLaw
open MeasureTheory Measure Set Metric Real Filter Topology Finset LowPassSchwartz FrequentPeaks
open scoped RealInnerProductSpace FourierTransform ENNReal MeasureTheory

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

def fourier (ν : Measure V) (ξ : V) : ℂ := charFun ν ((2*π) • ξ)

omit [FiniteDimensional ℝ V] [BorelSpace V] in
theorem fourier_eq_integral (ν : Measure V) (ξ : V) :
    fourier ν ξ=∫ x,phase ξ x ∂ν := by
  unfold fourier
  rw [charFun_apply]
  simp only [phase,real_inner_smul_right]

theorem fourier_continuous (ν : Measure V) [IsFiniteMeasure ν] : Continuous (fourier ν) :=
  continuous_charFun.comp (continuous_const.smul continuous_id)

omit [FiniteDimensional ℝ V] [BorelSpace V] in
theorem fourier_norm_le_one (ν : Measure V) [IsProbabilityMeasure ν] (ξ : V) :
    ‖fourier ν ξ‖≤1 := norm_charFun_le_one _

omit [MeasurableSpace V] [BorelSpace V] in
theorem phase_affine (A : V →L[ℝ] V) (b x ξ : V) :
    phase ξ (A x+b)=phase ξ b * phase (A.adjoint ξ) x := by
  unfold phase
  rw [inner_add_left,←A.adjoint_inner_right,mul_add,Complex.ofReal_add,add_mul,Complex.exp_add]
  exact mul_comm _ _

omit [FiniteDimensional ℝ V] in
private theorem phase_integrable (ν : Measure V) [IsFiniteMeasure ν] (ξ : V) :
    Integrable (phase ξ) ν :=
  ⟨(phase_measurable ξ).aestronglyMeasurable,
  HasFiniteIntegral.of_bounded (ae_of_all _ (fun x=>(phase_norm ξ x).le))⟩

theorem fourier_affine (ν : Measure V) [IsFiniteMeasure ν] (A : V →L[ℝ] V) (b ξ : V) :
    fourier (ν.map (fun x=>A x+b)) ξ = phase ξ b*fourier ν (A.adjoint ξ) := by
  simp only [fourier_eq_integral]
  have hA : AEMeasurable (fun x : V=>A x+b) ν :=
    (show Continuous (fun x : V=>A x+b) from A.continuous.add continuous_const).aemeasurable
  rw [integral_map hA ((phase_measurable ξ).aestronglyMeasurable)]
  simp_rw [phase_affine]
  exact integral_const_mul _ _

theorem fourier_similarity_equation {J : Type*}
    (B : Finset J) (p : J→ℝ) (A : J→(V→L[ℝ] V)) (b : J→V)
    (ν : Measure V) [IsProbabilityMeasure ν] (hp : ∀ i∈B,0≤p i)
    (hν : ν=∑ i∈B,ENNReal.ofReal (p i) • ν.map (fun x=>A i x+b i)) (ξ : V) :
    fourier ν ξ=∑ i∈B,(p i:ℂ)*phase ξ (b i)*fourier ν ((A i).adjoint ξ) := by
  let μ (i : J) := ν.map (fun x=>A i x+b i)
  let ν' (i : J) := ENNReal.ofReal (p i) • μ i
  have hi : ∀ i∈B,Integrable (phase ξ) (ν' i) := by
    intro i _
    letI : IsFiniteMeasure (μ i) := isFiniteMeasure_map ν (fun x=>A i x+b i)
    have H := phase_integrable (μ i) ξ
    exact H.smul_measure ENNReal.ofReal_ne_top
  calc
    fourier ν ξ = ∫ x,phase ξ x ∂(∑ i∈B,ν' i) := by rw [←fourier_eq_integral]; congr 1
    _ = ∑ i∈B,∫ x,phase ξ x ∂(ν' i) := integral_finset_sum_measure hi
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i hmem
      change (∫ x,phase ξ x ∂(ENNReal.ofReal (p i) • (ν.map (fun x=>A i x+b i))))=_
      rw [integral_smul_measure,ENNReal.toReal_ofReal (hp i hmem)]
      change (p i:ℂ)*(∫ x,phase ξ x ∂(ν.map (fun x=>A i x+b i)))=_
      rw [←fourier_eq_integral,fourier_affine,mul_assoc]

theorem fourier_conv (ν ν' : Measure V) [IsFiniteMeasure ν] [IsFiniteMeasure ν'] (ξ : V) :
    fourier (ν ∗ ν') ξ = fourier ν ξ*fourier ν' ξ := charFun_conv _

/-- The supply of peaks now follows from the self-similarity **measure**
equation, not an assumed Fourier recurrence. -/
theorem lacunary_peaks_of_similarity_measure {J : Type*}
    (B : Finset J) (p : J→ℝ) (A : J→(V→L[ℝ] V)) (v : J→V)
    (ν : Measure V) [IsProbabilityMeasure ν] (hp : ∀ i∈B,0≤p i)
    (hm : ∑ i∈B,p i=1)
    (hν : ν=∑ i∈B,ENNReal.ofReal (p i) • ν.map (fun x=>A i x+v i))
    {a b θ : ℝ} (ha : 0<a) (hb : 0≤b) (hb' : b<1)
    (hLower : ∀ i∈B,∀ ξ,a*‖ξ‖≤‖(A i).adjoint ξ‖)
    (hUpper : ∀ i∈B,∀ ξ,‖(A i).adjoint ξ‖≤b*‖ξ‖)
    (hPeak : ∀ R ε,0<ε → ∃ ξ : V,R≤‖ξ‖ ∧ θ-ε<‖fourier ν ξ‖) :
    ∃ ξ : ℕ→V,4≤‖ξ 0‖ ∧ (∀ j,θ≤‖fourier ν (ξ j)‖) ∧
      ∀ j,4*‖ξ j‖≤‖ξ (j+1)‖ ∧ ‖ξ (j+1)‖≤4/a*‖ξ j‖ :=
  lacunary_peaks_of_fourier_equation B p hp hm (fun i=>(A i).adjoint)
    (fourier ν) (fourier_continuous ν) (fun i ξ=>phase ξ (v i)) (fun _ _ _=>phase_norm _ _)
    (fourier_similarity_equation B p A v ν hp hν) ha hb hb' hLower hUpper hPeak

#print axioms fourier_similarity_equation
#print axioms fourier_conv
#print axioms lacunary_peaks_of_similarity_measure
end PeakFlat.ActualFourierLaw
