import ConditionalPowers.GaussianLaw
import ConditionalPowers.StableCap

/-! Gaussian energy with bounded weights on the original source.
The weights need not be functions of the observed position. -/
noncomputable section
namespace ConditionalPowers.ObservedGaussian

open MeasureTheory Set Metric GaussianPairs GaussianMajorant GaussianLaw ScaleConstants UniformScale TransverseMoment StableCap
open scoped ENNReal NNReal ComplexConjugate FourierTransform
variable {X V : Type*} [MeasurableSpace X] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

def observedTransform (μ : Measure X) (P : X → V) (f : X → ℂ) (ξ : V) :=
  ∫ x, f x * wave ξ (P x) ∂μ

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem continuous_wave_pair : Continuous (fun p : V×V => wave p.1 p.2) := by
  unfold wave
  fun_prop

theorem observed_transform_measurable (μ : Measure X) [IsFiniteMeasure μ]
    (P : X → V) (hP : Measurable P) (f : X → ℂ) (hf : Measurable f) :
    StronglyMeasurable (observedTransform μ P f) := by
  have hm : Measurable (fun p : V×X => f p.2 * wave p.1 (P p.2)) :=
    (hf.comp measurable_snd).mul (continuous_wave_pair.measurable.comp
      (measurable_fst.prodMk (hP.comp measurable_snd)))
  exact hm.stronglyMeasurable.integral_prod_right'

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem observed_transform_bound (μ : Measure X) [IsFiniteMeasure μ]
    (P : X → V) (f : X → ℂ) (hf : ∀ x, ‖f x‖≤1) (ξ : V) :
    ‖observedTransform μ P f ξ‖≤μ.real univ := by
  unfold observedTransform
  refine (norm_integral_le_integral_norm _).trans ?_
  have h : (fun u => ‖f u*wave ξ (P u)‖) ≤ᵐ[μ] (fun _ => (1:ℝ)) :=
    Filter.Eventually.of_forall fun u => by simpa only [norm_mul,wave_norm,mul_one] using hf u
  simpa only [integral_const,smul_eq_mul,mul_one] using integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun _ => norm_nonneg _) (integrable_const (1:ℝ)) h

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem observed_transform_pair (μ : Measure X) (P : X → V) (f : X → ℂ) (ξ : V) :
    ((‖observedTransform μ P f ξ‖^2 : ℝ):ℂ) =
      ∫ u, ∫ v, (f u*conj (f v))*(wave ξ (P u)*conj (wave ξ (P v))) ∂μ ∂μ := by
  let q (u : X) := f u*wave ξ (P u)
  have he (u v : X) : ((f u*conj (f v))*(wave ξ (P u)*conj (wave ξ (P v)))) =
      q u * conj (q v) := by simp only [q,map_mul]; ring
  have he' (u : X) : (∫ v, (f u*conj (f v))*(wave ξ (P u)*conj (wave ξ (P v))) ∂μ) =
      q u * conj (∫ v, q v ∂μ) := by
    simp_rw [he]
    exact (integral_const_mul (μ:=μ) (q u) (fun v => conj (q v))).trans
      (congrArg ((q u)*·) (integral_conj (μ:=μ) (f:=q)))
  simp_rw [he']
  have hq :
      (∫ u, q u * conj (∫ v, q v ∂μ) ∂μ) = (∫ u, q u ∂μ)*conj (∫ v, q v ∂μ) :=
    integral_mul_const (μ:=μ) (conj (∫ v, q v ∂μ)) q
  rw [hq,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  rfl

/-- Gaussian frequency energy is controlled just by the unweighted
observed pushforward, even for weights varying inside its fibres. -/
theorem observed_gaussian_law (μ : Measure X) [IsFiniteMeasure μ]
    (P : X → V) (hP : Measurable P) (f : X → ℂ) (hf : Measurable f)
    (hF : ∀ x, ‖f x‖≤1) {b : ℝ} (hb : 0<b) :
    (∫ ξ, ‖observedTransform μ P f ξ‖^2 ∂weightedVolume b) ≤
      ∫ x, ∫ y, kernel b x y ∂μ.map P ∂μ.map P := by
  let Γ := weightedVolume (V:=V) b
  letI : IsFiniteMeasure Γ := weightedVolume_finite hb
  let K (u : X×X) (ξ : V) :=
    (f u.1 * conj (f u.2))*(wave ξ (P u.1) * conj (wave ξ (P u.2)))
  have hw₁ : Measurable (fun p : (X×X)×V => wave p.2 (P p.1.1)) :=
    continuous_wave_pair.measurable.comp (measurable_snd.prodMk (hP.comp measurable_fst.fst))
  have hw₂ : Measurable (fun p : (X×X)×V => wave p.2 (P p.1.2)) :=
    continuous_wave_pair.measurable.comp (measurable_snd.prodMk (hP.comp measurable_fst.snd))
  have hm : Measurable (Function.uncurry K) := by
    exact ((hf.comp measurable_fst.fst).mul
      (Complex.continuous_conj.measurable.comp (hf.comp measurable_fst.snd))).mul
      (hw₁.mul (Complex.continuous_conj.measurable.comp hw₂))
  have hK : ∀ z : (X×X)×V, ‖Function.uncurry K z‖≤1 := by
    intro z
    change ‖(f z.1.1 * conj (f z.1.2))*(wave z.2 (P z.1.1) * conj (wave z.2 (P z.1.2)))‖≤1
    rw [norm_mul,norm_mul,norm_mul,Complex.norm_conj,Complex.norm_conj,wave_norm,wave_norm,one_mul,mul_one]
    exact mul_le_one₀ (hF _) (norm_nonneg _) (hF _)
  have hi : Integrable (Function.uncurry K) ((μ.prod μ).prod Γ) :=
    Integrable.of_bound hm.aestronglyMeasurable 1 (Filter.Eventually.of_forall hK)
  have hswap : Integrable (fun p : V×(X×X) => K p.2 p.1) (Γ.prod (μ.prod μ)) := hi.swap
  have hintegral :
      (∫ ξ, (↑(‖observedTransform μ P f ξ‖^2) : ℂ) ∂Γ) = ∫ u, ∫ ξ, K u ξ ∂Γ ∂μ.prod μ := by
    refine (integral_congr_ae ?_).trans (integral_integral_swap (f:=fun ξ u => K u ξ) hswap)
    filter_upwards [(integrable_prod_iff hswap.aestronglyMeasurable).mp hswap |>.1] with ξ hξ
    rw [integral_prod _ hξ, observed_transform_pair μ P f ξ]
  have hek (u : X×X) :
      (∫ ξ, K u ξ ∂Γ) = (f u.1*conj (f u.2))*(kernel b (P u.1) (P u.2) : ℂ) := by
    calc
      _ = (f u.1*conj (f u.2)) * (∫ ξ, wave ξ (P u.1)*conj (wave ξ (P u.2)) ∂Γ) :=
        integral_const_mul _ _
      _ = _ := by
        change (f u.1*conj (f u.2)) *
          (∫ ξ, wave ξ (P u.1)*conj (wave ξ (P u.2)) ∂weightedVolume b) = _
        rw [integral_wave_pair]
        exact congrArg ((f u.1*conj (f u.2))*·) (fourier_weight_eq_kernel hb (P u.1) (P u.2))
  have hkcont : Continuous (fun u : V×V => kernel b u.1 u.2) := by unfold kernel; fun_prop
  have hk' : Integrable (fun u : V×V => kernel b u.1 u.2) ((μ.map P).prod (μ.map P)) :=
    Integrable.of_bound hkcont.stronglyMeasurable.aestronglyMeasurable _
      (Filter.Eventually.of_forall fun u => by rw [Real.norm_of_nonneg (kernel_nonneg hb _ _)]; exact kernel_bounded hb _ _)
  have hKP : Integrable (fun u : X×X => kernel b (P u.1) (P u.2)) (μ.prod μ) := by
    have h := hk'
    rw [Measure.map_prod_map μ μ hP hP] at h
    exact (integrable_map_measure hkcont.stronglyMeasurable.aestronglyMeasurable
      (hP.prodMap hP).aemeasurable).mp h
  have hEq : (∫ u : X×X, kernel b (P u.1) (P u.2) ∂μ.prod μ) =
      ∫ x, ∫ y, kernel b x y ∂μ.map P ∂μ.map P := by
    rw [← integral_prod _ hk',Measure.map_prod_map μ μ hP hP]
    exact (integral_map (hP.prodMap hP).aemeasurable hkcont.stronglyMeasurable.aestronglyMeasurable).symm
  have hknorm (u : X×X) : ‖(f u.1*conj (f u.2))*(kernel b (P u.1) (P u.2) : ℂ)‖ ≤
      kernel b (P u.1) (P u.2) := by
    rw [norm_mul,norm_mul,Complex.norm_conj,Complex.norm_real,Real.norm_of_nonneg (kernel_nonneg hb _ _)]
    exact mul_le_of_le_one_left (kernel_nonneg hb _ _) (mul_le_one₀ (hF _) (norm_nonneg _) (hF _))
  have he : (↑(∫ ξ, ‖observedTransform μ P f ξ‖^2 ∂Γ) : ℂ) =
      ∫ u, (f u.1*conj (f u.2))*(kernel b (P u.1) (P u.2) : ℂ) ∂μ.prod μ := by
    exact (integral_ofReal (𝕜:=ℂ) (μ:=Γ) (f:=fun ξ => ‖observedTransform μ P f ξ‖^2)).symm.trans
      (hintegral.trans (integral_congr_ae (Filter.Eventually.of_forall hek)))
  have hn : 0≤(∫ ξ, ‖observedTransform μ P f ξ‖^2 ∂Γ) := integral_nonneg fun _ => sq_nonneg _
  rw [← hEq]
  calc
    _ = ‖(↑(∫ ξ, ‖observedTransform μ P f ξ‖^2 ∂Γ) : ℂ)‖ := by
      rw [Complex.norm_real,Real.norm_of_nonneg hn]
    _ ≤ _ := by
      rw [he]
      refine (norm_integral_le_integral_norm _).trans ?_
      exact integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _) hKP
        (Filter.Eventually.of_forall hknorm)

/-- The exact same Gaussian radius bound works for the transform of
a general subprobability multiplied by a uniformly bounded function. -/
theorem observed_frequency_ball_cap (μ : Measure X) [IsFiniteMeasure μ] (hμ : μ univ≤1)
    (P : X → V) (hP : Measurable P) (f : X → ℂ) (hf : Measurable f) (hF : ∀ x, ‖f x‖≤1)
    {b : ℝ} (hb : 0<b) (R : ℝ) {r : ℝ≥0} (hr : 0<r)
    (A : ℝ≥0∞) (hA : ∀ z, μ.map P (closedBall z r)≤A) :
    (∫⁻ ξ in closedBall (0:V) R, ENNReal.ofReal (‖observedTransform μ P f ξ‖^2)) ≤
      BothCaps.sourceBudget V b R r A := by
  let W := ENNReal.ofReal (Real.exp (b*R^2))
  let U (ξ : V) := ENNReal.ofReal (‖observedTransform μ P f ξ‖^2)
  let τ := μ.map P
  letI : IsFiniteMeasure τ := by dsimp only [τ]; infer_instance
  let Γ := weightedVolume (V:=V) b
  haveI : IsFiniteMeasure Γ := weightedVolume_finite hb
  have hU : Measurable U := ENNReal.measurable_ofReal.comp
    ((observed_transform_measurable μ P hP f hf).measurable.norm.pow_const 2)
  have hΓ : (∫⁻ ξ, U ξ ∂Γ) =
      ∫⁻ ξ, ENNReal.ofReal (weight b ξ) * U ξ := by
    change (∫⁻ ξ, U ξ ∂weightedVolume b) = _
    rw [weightedVolume,lintegral_withDensity_eq_lintegral_mul _
      (measurable_weightNN b).coe_nnreal_ennreal hU]
    rfl
  have hWeight : Measurable (fun ξ : V => ENNReal.ofReal (weight b ξ)) := by
    unfold weight
    fun_prop
  have hK : (∫⁻ ξ in closedBall (0:V) R,U ξ) ≤ W*(∫⁻ ξ, U ξ ∂Γ) := by
    rw [hΓ,← lintegral_const_mul W (hWeight.mul hU)]
    calc
      _ ≤ ∫⁻ ξ in closedBall (0:V) R, W*(ENNReal.ofReal (weight b ξ)*U ξ) := by
        apply setLIntegral_mono' isClosed_closedBall.measurableSet
        intro ξ hξ
        rw [← mul_assoc,← ENNReal.ofReal_mul (Real.exp_pos _).le]
        refine (one_mul (U ξ)).symm.le.trans (mul_le_mul_left ?_ _)
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (one_le_dilated_weight hb.le
          (by simpa only [mem_closedBall,dist_zero_right] using hξ))
      _ ≤ _ := setLIntegral_le_lintegral _ _
  have hi : Integrable (fun ξ => ‖observedTransform μ P f ξ‖^2) Γ := by
    refine Integrable.of_bound ((observed_transform_measurable μ P hP f hf).norm.pow 2).aestronglyMeasurable
      ((μ.real univ)^2) (Filter.Eventually.of_forall fun ξ => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (observed_transform_bound μ P f hF ξ) 2
  have hγ := ENNReal.ofReal_le_ofReal (observed_gaussian_law μ P hP f hf hF hb)
  rw [ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun _ => sq_nonneg _)] at hγ
  have hI : Integrable (fun p : V×V => kernel b p.1 p.2) (τ.prod τ) := by
    have hc : Continuous (fun p : V×V => kernel b p.1 p.2) := by unfold kernel; fun_prop
    exact Integrable.of_bound hc.stronglyMeasurable.aestronglyMeasurable _
      (Filter.Eventually.of_forall fun x => by rw [Real.norm_of_nonneg (kernel_nonneg hb _ _)]; exact kernel_bounded hb _ _)
  rw [ofReal_integral_eq_lintegral_ofReal hI.integral_prod_left
    (Filter.Eventually.of_forall fun _ => integral_nonneg (kernel_nonneg hb _))] at hγ
  simp_rw [ofReal_integral_eq_lintegral_ofReal (gaussian_kernel_integrable τ hb _)
    (Filter.Eventually.of_forall fun _ => kernel_nonneg hb _ _)] at hγ
  refine hK.trans (mul_le_mul_right (hγ.trans ?_) _)
  apply (lintegral_mono (fun z => law_kernel_lintegral_cap τ hb hr A hA z)).trans
  rw [lintegral_const]
  have hτ : τ univ≤1 := by
    simpa only [τ,Measure.map_apply hP MeasurableSet.univ,preimage_univ] using hμ
  exact mul_le_of_le_one_right' hτ

/-- An observed, boundedly weighted law with upper Frostman cap
`A M^(-d+η)` keeps its `O(M^η)` Fourier energy estimate under
an `O(M⁻¹)` observation change, with constants independent of scale,
weight, law and maps. This is the analytic bound used on the
bounded-source derivative terms in the local band argument. -/
theorem stable_weighted_frequency_energy (A : ℝ≥0∞) (hAf : A < ∞)
    (C : ℝ≥0) (R : ℝ) (η : ℝ) :
    ∃ D : ℝ≥0∞, D<∞ ∧ ∀ (M : ℝ) (_ : 0<M)
      (μ : Measure X) [IsFiniteMeasure μ] (_ : μ univ≤1)
      (P Q : X → V) (_ : Measurable P) (_ : Measurable Q)
      (_ : ∀ᵐ u ∂μ, dist (Q u) (P u) ≤ (C:ℝ)/M)
      (_ : ∀ z, μ.map P (closedBall z M⁻¹) ≤
        A*ENNReal.ofReal (M^(-(Module.finrank ℝ V:ℝ)+η)))
      (f : X → ℂ) (_ : Measurable f) (_ : ∀ u, ‖f u‖≤1),
      (∫⁻ ξ in closedBall (0:V) (2*R*M), ENNReal.ofReal (‖observedTransform μ Q f ξ‖^2)) ≤
        D*ENNReal.ofReal (M^η) := by
  let d := Module.finrank ℝ V
  obtain ⟨r,hr,hratio⟩ := exists_source_shell_ratio d
  let A' := ENNReal.ofReal ((1+2*(r:ℝ))^d) * ENNReal.ofReal ((1+2*(1+(C:ℝ)))^d) * A
  have hA' : A'<∞ := ENNReal.mul_lt_top
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top) hAf
  let D := BothCaps.sourceBudget V 1 (2*R) r A'
  have hsr : ENNReal.ofReal (Real.exp (-Real.pi^2*(r:ℝ)^2)) * ENNReal.ofReal (2^d) < 1 := by
    rwa [← ENNReal.ofReal_mul (Real.exp_pos _).le,ENNReal.ofReal_lt_one]
  have hDf : D<∞ := by
    unfold D BothCaps.sourceBudget
    apply ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    apply ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hA'))
    rw [ENNReal.inv_lt_top,tsub_pos_iff_lt]
    simpa only [div_one] using hsr
  refine ⟨D,hDf,?_⟩
  intro M hM μ _ hμ P Q hP hQ hD hA f hf hF
  let W := ENNReal.ofReal (M^(-(Module.finrank ℝ V:ℝ)+η))
  have hA₁ (z : V) := map_unit_scale_stable μ P Q hP hQ hM C (A*W) hD hA z
  have hA₂ (z : V) : μ.map Q (closedBall z ((r:ℝ)/M)) ≤ A'*W :=
    (enlarge_physical_cap (μ.map Q) hM r _ hA₁ z).trans_eq (by dsimp [A']; ac_rfl)
  have hρ : 0<r/⟨M,hM.le⟩ := div_pos hr hM
  have h := observed_frequency_ball_cap μ hμ Q hQ f hf hF
    (b:=((M^2)⁻¹)) (inv_pos.mpr (by positivity)) (2*R*M) hρ (A'*W)
      (by simpa only [NNReal.coe_div,NNReal.coe_mk] using hA₂)
  exact h.trans_eq (scaled_sourceBudget V hM R r A' η)

end ConditionalPowers.ObservedGaussian
