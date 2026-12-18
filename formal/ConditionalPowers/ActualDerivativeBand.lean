import ConditionalPowers.DerivativeEnergy
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Gaussian energy of true directional derivatives of the observed
Fourier law, with its nonconstant frequency dependence separated from
the weights on the original law. -/
noncomputable section
namespace ConditionalPowers.ActualDerivativeBand
open MeasureTheory Set Metric GaussianPairs ObservedGaussian ParametricWave PhaseDerivatives DerivativeEnergy
open scoped ENNReal NNReal RealInnerProductSpace

variable {X V I : Type*} [MeasurableSpace X] [Fintype I]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- Bounds actual n-th derivatives in the direction of a family of
observations changing at rate at most L/M. The coefficient dimensions
and L are fixed before the scale; the right hand side uses the same
source-only Gaussian bound as the original law. -/
theorem actual_directional_energy (b : OrthonormalBasis I ℝ V)
    (μ : Measure X) [IsFiniteMeasure μ] (P Q : X→V) (hP : Measurable P) (hQ : Measurable Q)
    {M L R : ℝ} (hM : 0<M) (hL : 0<L) (hR : 0≤R) (hQb : ∀ x, ‖Q x‖≤L/M)
    (n : ℕ) (A : ℝ≥0∞)
    (hA : ∀ f : X→ℂ, Measurable f → (∀ x, ‖f x‖≤1) →
      (∫⁻ ξ in closedBall (0:V) (R*M), ENNReal.ofReal (‖observedTransform μ P f ξ‖^2))≤A) :
    (∫⁻ ξ in closedBall (0:V) (R*M), ENNReal.ofReal
      (‖iteratedDeriv n (fun t : ℝ => observedTransform μ (fun x => P x+t • Q x) 1 ξ) 0‖^2)) ≤
      (Fintype.card (Fin n→I) : ℝ≥0∞)^2 * ENNReal.ofReal ((2*Real.pi*R*L)^(2*n))*A := by
  let p (i : I) (x : X) : ℂ := ((M/L)*⟪b i,Q x⟫ : ℝ)
  let c (i : I) (ξ : V) : ℂ := (((-2*Real.pi*L)/M * ⟪ξ,b i⟫ : ℝ):ℂ)*Complex.I
  have hpm (i : I) : Measurable (p i) :=
    (show Continuous (fun v : V => (((M/L)*⟪b i,v⟫ : ℝ):ℂ)) by fun_prop).measurable.comp hQ
  have hb (i : I) : ‖b i‖ = 1 := b.orthonormal.norm_eq_one i
  have hp (i : I) (x : X) : ‖p i x‖≤1 := by
    dsimp only [p]
    rw [Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_nonneg (div_nonneg hM.le hL.le)]
    have h := abs_real_inner_le_norm (b i) (Q x)
    rw [hb,one_mul] at h
    calc
      _ ≤ (M/L)*(L/M) := mul_le_mul_of_nonneg_left (h.trans (hQb x)) (by positivity)
      _ = 1 := by field_simp
  have hc (i : I) (ξ : V) (hξ : ξ∈closedBall (0:V) (R*M)) : ‖c i ξ‖≤2*Real.pi*R*L := by
    have hξ' : ‖ξ‖≤R*M := by simpa only [mem_closedBall,dist_zero_right] using hξ
    dsimp only [c]
    rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_mul,
      abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by nlinarith [Real.pi_pos]) hM.le),
      show -(-2*Real.pi*L/M)=2*Real.pi*L/M by ring]
    have h := abs_real_inner_le_norm ξ (b i)
    rw [hb,mul_one] at h
    calc
      _ ≤ (2*Real.pi*L/M)*(R*M) := mul_le_mul_of_nonneg_left (h.trans hξ') (by positivity)
      _ = _ := by field_simp
  have he (ξ : V) (x : X) : frequencyFactor (drift ξ (Q x)) = ∑ i, c i ξ * p i x := by
    rw [frequencyFactor,drift,← b.sum_inner_mul_inner ξ (Q x)]
    simp only [p,c,Complex.ofReal_mul]
    rw [Complex.ofReal_sum]
    simp_rw [Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    rw [← Complex.ofReal_mul,← Complex.ofReal_mul]
    push_cast
    have hMc : (M:ℂ)≠0 := by exact_mod_cast hM.ne'
    have hLc : (L:ℂ)≠0 := by exact_mod_cast hL.ne'
    field_simp [hMc,hLc]
  refine (le_of_eq (setLIntegral_congr_fun isClosed_closedBall.measurableSet
    (g := fun ξ => ENNReal.ofReal (‖observedTransform μ P
      (fun x => (∑ i,c i ξ*p i x)^n) ξ‖^2)) ?_)).trans ?_
  · intro ξ hξ
    dsimp only
    have hξ' : ‖ξ‖≤R*M := by simpa only [mem_closedBall,dist_zero_right] using hξ
    rw [line_observation_derivatives μ P Q hP hQ 1 measurable_const ξ n zero_le_one
      (Filter.Eventually.of_forall (fun _ => by simp))
      (Filter.Eventually.of_forall (fun x => bounded_scaled_drift ξ (Q x) hM hR hξ' (hQb x)))]
    simp only [zero_smul,add_zero,Pi.one_apply,one_mul,he]
  · exact coordinate_energy μ P hP p hpm hp c (closedBall 0 (R*M))
      isClosed_closedBall.measurableSet _ hc n A hA

/-- Uniform coefficient-derivative energy from the original small-ball
cap and a bounded observation change. The constant is independent of
the law, perturbation, direction, and scale. -/
theorem uniform_directional_energy (b : OrthonormalBasis I ℝ V)
    (A : ℝ≥0∞) (hAf : A<∞) (C : ℝ≥0) (L R : ℝ) (hL : 0<L) (hR : 0≤R)
    (η : ℝ) (n : ℕ) :
    ∃ D : ℝ≥0∞, D<∞ ∧ ∀ (M : ℝ) (_ : 0<M) (μ : Measure X) [IsFiniteMeasure μ]
      (_ : μ univ≤1) (P P' Q : X→V) (_ : Measurable P) (_ : Measurable P')
      (_ : Measurable Q) (_ : ∀ᵐ x ∂μ, dist (P' x) (P x) ≤ (C:ℝ)/M)
      (_ : ∀ z, μ.map P (closedBall z M⁻¹)≤
        A*ENNReal.ofReal (M^(-(Module.finrank ℝ V:ℝ)+η)))
      (_ : ∀ x, ‖Q x‖≤L/M),
      (∫⁻ ξ in closedBall (0:V) (R*M), ENNReal.ofReal
        (‖iteratedDeriv n (fun t : ℝ => observedTransform μ (fun x => P' x+t • Q x) 1 ξ) 0‖^2)) ≤
        D*ENNReal.ofReal (M^η) := by
  obtain ⟨D,hD,H⟩ := stable_weighted_frequency_energy (X:=X) (V:=V) A hAf C (R/2) η
  let B := (Fintype.card (Fin n→I) : ℝ≥0∞)^2 * ENNReal.ofReal ((2*Real.pi*R*L)^(2*n))
  have hB : B<∞ := ENNReal.mul_lt_top (by finiteness) ENNReal.ofReal_lt_top
  refine ⟨B*D,ENNReal.mul_lt_top hB hD,?_⟩
  intro M hM μ _ hprob P P' Q hP hP' hQ hPdist hCap hQb
  rw [mul_assoc]
  refine actual_directional_energy b μ P' Q hP' hQ hM hL hR hQb n _ ?_
  intro f hf hfb
  simpa only [show 2*(R/2)=R by ring] using H M hM μ hprob P P' hP hP' hPdist hCap f hf hfb

end ConditionalPowers.ActualDerivativeBand
