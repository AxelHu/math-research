import ConditionalPowers.CutBandEnergy

/-! Decay of the actual multivariable parameter Fourier coefficients,
from the stopped tail's original small-ball cap. -/
noncomputable section
set_option maxHeartbeats 3000000
namespace ConditionalPowers.ActualCoefficientDecay
open MeasureTheory Metric Set ObservedGaussian ActualDerivativeBand CutAmplitude CutDirectional
  DirectionalIBP DirectionalCoefficientEnergy CutBandEnergy
open scoped ENNReal NNReal FourierTransform
variable {X V W I : Type*} [MeasurableSpace X] [Fintype I]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- The actual cutoff affine amplitude has power-decaying
multivariable Fourier coefficients in outer frequency L². The
coefficient constant is fixed before the scale, source law,
observations, or the frequency mode. -/
theorem actual_coefficient_decay (b : OrthonormalBasis I ℝ V)
    (χ : SchwartzMap W ℂ) (hχ : HasCompactSupport (χ : W→ℂ))
    (ρ L R : ℝ) (hρ : 0≤ρ) (hL : 0<L) (hR : 0≤R)
    (hχρ : tsupport (χ : W→ℂ) ⊆ closedBall 0 ρ)
    (A : ℝ≥0∞) (hAf : A<∞) (η : ℝ) (n : ℕ) :
    ∃ D : ℝ≥0∞, D<∞ ∧
      ∀ (M : ℝ) (_ : 0<M) (μ : Measure X) [IsFiniteMeasure μ] (_ : μ univ≤1)
        (P : X→V) (hP : Measurable P) (T : X→W→L[ℝ] V)
        (_ : Measurable (fun p : W × X => T p.2 p.1))
        (hT' : ∀ ξ, Measurable (fun x => (T x).adjoint ξ))
        (_ : ∀ x, ‖T x‖≤L/M)
        (R' : V→ℝ) (hTb : ∀ ξ x, ‖(T x).adjoint ξ‖≤R' ξ)
        (_ : ∀ z, μ.map P (closedBall z M⁻¹)≤
          A*ENNReal.ofReal (M^(-(Module.finrank ℝ V:ℝ)+η)))
        (w : W),
      (∫⁻ ξ in closedBall (0:V) (R*M),
        ENNReal.ofReal (‖𝓕 (cutSchwartz μ P hP T ξ (hT' ξ) (R' ξ) (hTb ξ) χ hχ : W→ℂ) w‖^2)) ≤
        D*ENNReal.ofReal (((1+‖w‖)^(2*n))⁻¹)*ENNReal.ofReal (M^η) := by
  let S := closedBall (0:W) ρ
  have hS : MeasurableSet S := isClosed_closedBall.measurableSet
  have hSf : volume S<∞ := (isCompact_closedBall _ _).measure_lt_top
  let C : ℝ≥0 := ⟨L*ρ,mul_nonneg hL.le hρ⟩
  choose B hB HB using fun k : ℕ => uniform_directional_energy (X:=X) b A hAf C L R hL hR η k
  let E (k : ℕ) := (k+1 : ℝ≥0∞)*∑ j∈Finset.range (k+1),
    ENNReal.ofReal ((cutoffFactor χ k j)^2)*B (k-j)
  have hE (k : ℕ) : E k<∞ := ENNReal.mul_lt_top (by finiteness)
    (ENNReal.sum_lt_top.mpr fun j _ => ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hB _))
  let D := ENNReal.ofReal (2*((2:ℝ)^n)^2) * (volume S)^2*(E 0+E n)
  have hD : D<∞ := ENNReal.mul_lt_top
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.pow_lt_top hSf))
    (ENNReal.add_lt_top.mpr ⟨hE 0,hE n⟩)
  refine ⟨D,hD,?_⟩
  intro M hM μ _ hprob P hP T hT hT' hTn R' hTb hCap w
  let m : W := ‖w‖⁻¹ • w
  have hm : ‖m‖≤1 := by
    by_cases hw : w=0
    · simp [m,hw]
    · dsimp only [m]
      rw [norm_smul_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
  let ν := (volume : Measure V).restrict (closedBall 0 (R*M))
  let G (ξ : V) := cutSchwartz μ P hP T ξ (hT' ξ) (R' ξ) (hTb ξ) χ hχ
  let H := ENNReal.ofReal (M^η)
  have hb (x : X) : ‖T x m‖≤L/M :=
    ((T x).le_opNorm m).trans ((mul_le_of_le_one_right (norm_nonneg _) hm).trans (hTn x))
  have hWhole (k : ℕ) : Measurable (fun p : W × V => ‖repeated m k (G p.2) p.1‖ₑ^2) :=
    (cut_deriv_joint_measurable μ P hP T hT hT' R' hTb χ hχ m _ hb k).enorm.pow_const 2
  have hi (u : W) (hu : u∈S) (k : ℕ) :
      (∫⁻ ξ, ‖repeated m k (G ξ) u‖ₑ^2 ∂ν) ≤ E k*H := by
    let P' (x : X) := P x+T x u
    have hP' : Measurable P' := hP.add (hT.comp (measurable_const.prodMk measurable_id))
    have hQ : Measurable (fun x => T x m) := hT.comp (measurable_const.prodMk measurable_id)
    have hu' : ‖u‖≤ρ := by simpa only [S,mem_closedBall,dist_zero_right] using hu
    have hDist : ∀ᵐ x ∂μ, dist (P' x) (P x)≤(C:ℝ)/M := by
      refine Filter.Eventually.of_forall fun x => ?_
      rw [show dist (P' x) (P x)=‖T x u‖ by simp [P',dist_eq_norm]]
      calc
        _ ≤ ‖T x‖*‖u‖ := (T x).le_opNorm _
        _ ≤ (L/M)*ρ := mul_le_mul (hTn x) hu' (norm_nonneg _) (by positivity)
        _ = _ := by change (L/M)*ρ = (L*ρ)/M; ring
    have hEach (j : ℕ) (_ : j≤k) :
        (∫⁻ ξ, ENNReal.ofReal (‖observedDeriv μ P T m j u ξ‖^2) ∂ν)≤B j*H :=
      HB j M hM μ hprob P P' (fun x => T x m) hP hP' hQ hDist hCap hb
    simp_rw [← ofReal_norm_eq_enorm,← ENNReal.ofReal_pow (norm_nonneg _)]
    refine (cut_deriv_frequency_energy μ P hP T hT hT' R' hTb χ hχ m u hm _ hb k ν
      (fun j => B j*H) hEach).trans_eq ?_
    dsimp only [E]
    simp only [← mul_assoc,← Finset.sum_mul]
  have ht (k : ℕ) :
      (∫⁻ ξ, ∫⁻ u in S, ‖repeated m k (G ξ) u‖ₑ^2 ∂volume ∂ν) ≤ volume S*E k*H := by
    rw [lintegral_lintegral_swap (f:=fun (ξ : V) (u : W) => ‖repeated m k (G ξ) u‖ₑ^2)
      ((hWhole k).comp measurable_swap).aemeasurable]
    refine (setLIntegral_mono' hS fun u hu => hi u hu k).trans_eq ?_
    rw [lintegral_const,Measure.restrict_apply MeasurableSet.univ,univ_inter]
    ac_rfl
  have hz (ξ : V) (u : W) (hu : u∉S) : G ξ u=0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hu (hχρ ((cut_support μ P hP T ξ
      (hT' ξ) (R' ξ) (hTb ξ) χ hχ) h)))
  have hz' (ξ : V) (u : W) (hu : u∉S) : repeated m n (G ξ) u=0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hu (hχρ ((cut_support μ P hP T ξ
      (hT' ξ) (R' ξ) (hTb ξ) χ hχ) (repeated_support m n _ h))))
  have hMeas : AEMeasurable (fun ξ => ∫⁻ u in S, ‖G ξ u‖ₑ^2) ν :=
    (((hWhole 0).comp measurable_swap).lintegral_prod_right' (ν:=(volume : Measure W).restrict S)).aemeasurable
  refine (coefficient_energy_directional ν G w n S hSf hz hz' hMeas _ _ (ht 0) (ht n)).trans_eq ?_
  have e : 2*((2:ℝ)^n/(1+‖w‖)^n)^2 = (2*((2:ℝ)^n)^2)*((1+‖w‖)^(2*n))⁻¹ := by
    rw [div_pow,← pow_mul,mul_comm n 2,div_eq_mul_inv]
    ring
  rw [e,ENNReal.ofReal_mul (by positivity)]
  dsimp only [D]
  rw [← add_mul, ← mul_add]
  simp only [H,pow_two]
  ac_rfl

end ConditionalPowers.ActualCoefficientDecay
