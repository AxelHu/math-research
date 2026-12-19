import PeakFlat.IndependentSignedTests
import PeakFlat.FourierCellEntropy
import PeakFlat.ConvolutionEntropy

/-! The finite renewal path tests converge to the actual integrals
against the mfold convolution probability. This identity is complex
until the last step, so neither cancellation nor the negative-test
tail is lost by taking absolute values. -/
noncomputable section
namespace PeakFlat.TruePhaseTestLimit
open MeasureTheory Filter Topology Finset
open PeakFlat.RieszOrthogonality PeakFlat.SignedLocalClock PeakFlat.PaddedPhaseGauge
  PeakFlat.IndependentSignedTests PeakFlat.PhaseTestTail PeakFlat.FourierCellEntropy
  PeakFlat.ActualLocalPhaseClock PeakFlat.ActualMultifrequencyRenewal
  PeakFlat.LabeledPhaseTransfer PeakFlat.FiniteClockPaths PeakFlat.ConvolutionEntropy
  PeakFlat.ActualFourierLaw PeakFlat.LowPassSchwartz
open scoped NNReal ENNReal ComplexConjugate
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
variable {K I : Type*} [Fintype I] [Fintype K]

theorem signedValue_pow (a : Fin 3) (z : ℂ) (m : ℕ) :
    signedValue a (z^m)=(signedValue a z)^m := by
  induction m with
  | zero => simp only [pow_zero,signedValue_one]
  | succ m ih => rw [pow_succ,pow_succ,signedValue_mul,ih]

theorem coefficient_gauge {q : ℕ} (g : Fin q→ℂ) (α : ℝ) (σ : Fin q→Fin 3) (m : ℕ)
    (j : Fin q) :
    coefficientLetter (fun j=>((g j)^m)⁻¹) α σ j=
      coefficientLetter (fun _=>1) α σ j/(signedValue (σ j) (g j))^m := by
  have hInv : signedValue (σ j) (((g j)^m)⁻¹)=((signedValue (σ j) (g j))^m)⁻¹ := by
    rw [←one_div,signedValue_div,signedValue_one,signedValue_pow,one_div]
  have hCoeff (w : Fin q→ℂ) :
      coefficientLetter w α σ j=coefficientLetter (fun _=>1) α σ j*signedValue (σ j) (w j) := by
    by_cases h₀ : σ j=0
    · simp [coefficientLetter,signedValue,h₀]
    · by_cases h₁ : σ j=1
      · simp [coefficientLetter,signedValue,h₁]
      · simp [coefficientLetter,signedValue,h₀,h₁]
  rw [hCoeff,hInv,div_eq_mul_inv]

def phaseReading {q : ℕ} (ξ : ℕ→V) (g : Fin q→ℂ) (m : ℕ) (j : Fin q) (x : V) :=
  (((g j)^m)⁻¹*phase (ξ j) x).re

theorem real_integral_phase_test_expansion {q : ℕ} (ν : Measure V) [IsProbabilityMeasure ν]
    (ξ : ℕ→V) (g : Fin q→ℂ) (m : ℕ) (α : ℝ) :
    ((∫ x,phaseTest (phaseReading ξ g m) α x ∂(convolutionPower ν m)):ℂ)=
      ∑ σ : Fin q→Fin 3,(∏ j,coefficientLetter (fun _=>1) α σ j)*
        (fourier ν (signedFrequency ξ σ)/(∏ j,signedValue (σ j) (g j)))^m := by
  let μ := convolutionPower ν m
  letI : IsProbabilityMeasure μ := convolutionPower_probability ν m
  let w (j : Fin q) := ((g j)^m)⁻¹
  let C (σ : Fin q→Fin 3) := ∏ j,coefficientLetter w α σ j
  have hInt (σ : Fin q→Fin 3) : Integrable (phase (signedFrequency ξ σ)) μ :=
    ⟨(phase_measurable _).aestronglyMeasurable,HasFiniteIntegral.of_bounded
      (ae_of_all _ (fun x=>(phase_norm _ x).le))⟩
  change (∫ x,(realRiesz ξ phase w α x:ℂ) ∂μ)=_
  simp_rw [ofReal_realRiesz,riesz_total_expansion ξ phase phase_zero phase_add phase_neg w α]
  rw [integral_finset_sum _ (fun σ _=>(hInt σ).const_mul (C σ))]
  change (∑ σ : Fin q→Fin 3,∫ x,C σ*phase (signedFrequency ξ σ) x ∂μ)=_
  refine Finset.sum_congr rfl (fun σ _=>?_ )
  have Hconst : (∫ x,C σ*phase (signedFrequency ξ σ) x ∂μ)=
      C σ*(∫ x,phase (signedFrequency ξ σ) x ∂μ) :=
    MeasureTheory.integral_const_mul (μ:=μ) (C σ) (phase (signedFrequency ξ σ))
  refine Hconst.trans ?_
  rw [←fourier_eq_integral μ]
  change C σ*fourier (convolutionPower ν m) _=_
  rw [fourier_convolutionPower]
  simp only [C,w,coefficient_gauge,Finset.prod_div_distrib,Finset.prod_pow,div_pow]
  ring

theorem true_independent_phase_test_limit {q : ℕ} (c : ℕ→ℤ)
    (p : I→ℝ) (A : I→(V→L[ℝ] V)) (b : I→V)
    (ν : Measure V) [IsProbabilityMeasure ν] (hp : ∀ i,0≤p i) (hm : ∑ i,p i=1)
    (hν : ν=∑ i,ENNReal.ofReal (p i) • ν.map (fun x=>A i x+b i))
    (d : I→ℕ) (R : I→Equiv.Perm K) (hd : ∀ i,0<d i) (ω : ℤ→K→V)
    (hω : ∀ n k i,(A i).adjoint (ω n k)=ω (n-d i) (R i k))
    (hDecay : ∀ k,Tendsto (ω · k) atBot (𝓝 0))
    (u : ℤ→K→ℂ) (hu : ∀ n k,‖u n k‖=1) (k : K) (m : ℕ) (α : ℝ) :
    let ξ (j : ℕ) := ω (c j) k
    let g (j : Fin q) := padGauge u (c j) k
    let L (j : Fin q) (t : ℕ) := localPhase d R u ω b (c j-t)
    Tendsto (fun N=>jointTestMoment (prob d p) (next d R) L m N (.inl k) α) atTop
      (𝓝 (∫ x,phaseTest (phaseReading ξ g m) α x ∂(convolutionPower ν m))) := by
  intro ξ g L
  have hM (σ : Fin q→Fin 3) :
      Tendsto (fun N=>singleSignedMoment (prob d p) (next d R) L N (.inl k) σ) atTop
        (𝓝 (fourier ν (signedFrequency ξ σ)/(∏ j,signedValue (σ j) (g j)))) := by
    have hL (t : ℕ) (s : PeakFlat.TransitMarkovKernel.State K d) (e : I⊕Unit) :
        ‖∏ j,signedValue (σ j) (L j t s e)‖≤1 := by
      simp only [L,norm_prod,signedValue_norm _ (local_phase_norm d R u ω b hu _ _ _),prod_const_one,le_refl]
    have H := true_signed_local_phase_limit (fun j : Fin q=>c j) σ p A b ν hp hm hν d R hd
      ω hω hDecay u hu k
    have hF : (∑ j,signedVector (σ j) (ω (c j) k))=signedFrequency ξ σ := rfl
    simp only [hF,←show (∏ j,signedValue (σ j) (g j))=(∏ j,signedValue (σ j) (padGauge u (c j) k)) from rfl] at H
    refine H.congr (fun N=>?_ )
    have E := complex_path_transfer (prob d p) (next d R) (labeled_nonnegative d p hp) (labeled_row d p hm)
      (fun t s e=>∏ j,signedValue (σ j) (L j t s e)) hL 0 N (fun _=>1) (.inl k)
    simpa only [L,mul_one,singleSignedMoment] using E
  have H := tendsto_finset_sum (Finset.univ : Finset (Fin q→Fin 3))
    (fun σ _=>(hM σ).pow m |>.const_mul (∏ j,coefficientLetter (fun _=>1) α σ j))
  simp_rw [←jointTestMoment_expansion] at H
  rw [←real_integral_phase_test_expansion ν ξ g m α] at H
  have H' := (Complex.continuous_re.continuousAt.tendsto).comp H
  simpa only [Function.comp_def,integral_complex_ofReal,Complex.ofReal_re] using H'

#print axioms real_integral_phase_test_expansion
#print axioms true_independent_phase_test_limit
end PeakFlat.TruePhaseTestLimit
