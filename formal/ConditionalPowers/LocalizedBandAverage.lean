import ConditionalPowers.ParameterAverage

/-! The physical averaged L¹ band bound from the genuinely observed
finite cell laws and the frequency energy on the cutoff support. -/
noncomputable section
namespace ConditionalPowers.LocalizedBandAverage
open MeasureTheory Set Metric LocalizedTail BandConvolution ScaledBand ParameterAverage
open scoped ENNReal FourierTransform
variable {U V : Type*} [MeasurableSpace U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- From the genuine Fourier energy of each observed measure on the
frequency band to the average physical L¹ estimate. The mass of the
cell and the Plancherel scaling have already cancelled. -/
theorem actual_localized_average
    (g : SchwartzMap V ℂ) (hg : HasCompactSupport (g : V→ℂ))
    (E : Set V) (hE : MeasurableSet E) (hgE : ∀ z, z∉E → g z=0)
    (r s : ℝ) (hs : 0≤s) (N : ℕ) :
    ∃ C : ℝ≥0∞, C<∞ ∧ ∀ (M : ℝ) (_ : 0<M) (σ : Measure U) (_ : σ univ≤1)
      (μ : U→Measure V) (_ : ∀ u, IsFiniteMeasure (μ u))
      (center : U→V) (_ : ∀ᵐ u ∂σ, μ u univ≤1 ∧ ∀ᵐ y ∂μ u, dist y (center u)≤r/M)
      (_ : AEMeasurable (fun u => ∫⁻ z in (fun z : V => M⁻¹ • z) ⁻¹' E, ‖negChar (μ u) (M • z)‖ₑ^2) σ)
      (D : ℝ≥0∞)
      (_ : (∫⁻ u,∫⁻ z in (fun z : V => M⁻¹ • z) ⁻¹' E, ‖negChar (μ u) (M • z)‖ₑ^2 ∂volume ∂σ)≤D),
      (∫⁻ u,∫⁻ x, ‖smoothed (dilated (𝓕⁻ (g : V→ℂ)) (M^2)) (μ u) x‖ₑ ∂volume ∂σ) ≤
        C*ENNReal.ofReal (((1+M*s)^N)⁻¹) +
        (volume (closedBall (0:V) (r+s)) * ENNReal.ofReal ((SchwartzMap.seminorm ℝ 0 0 g)^2) * D)^(1/2:ℝ) := by
  obtain ⟨C,hC,H⟩ := local_band_reduction g hg r s hs N
  refine ⟨C,hC,?_⟩
  intro M hM σ hσ μ hFin center hCells hMeas D hD
  let S := (fun z : V => M⁻¹ • z) ⁻¹' E
  have hS : MeasurableSet S := (measurable_const.smul measurable_id) hE
  let A := ENNReal.ofReal ((SchwartzMap.seminorm ℝ 0 0 g)^2)
  have hf (u : U) : (∫⁻ z, ‖g (M⁻¹ • z)*negChar (μ u) (M • z)‖ₑ^2) ≤
      A * (∫⁻ z in S,‖negChar (μ u) (M • z)‖ₑ^2) := by
    have Hm : Measurable (fun z : V => ‖negChar (μ u) (M • z)‖ₑ^2) := by
      letI := hFin u
      unfold negChar
      exact (continuous_charFun.comp (continuous_const.smul
        (continuous_const.smul continuous_id))).measurable.enorm.pow_const 2
    rw [← lintegral_const_mul _ Hm,← lintegral_indicator hS]
    apply lintegral_mono
    intro z
    dsimp only
    by_cases hz : z∈S
    · rw [indicator_of_mem hz,← ofReal_norm_eq_enorm,← ofReal_norm_eq_enorm,
        norm_mul,← ENNReal.ofReal_pow (by positivity),mul_pow,← ENNReal.ofReal_pow (norm_nonneg _),
        ENNReal.ofReal_mul (sq_nonneg _)]
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal
        (pow_le_pow_left₀ (norm_nonneg _) (g.norm_le_seminorm ℝ _) 2)) _
    · rw [indicator_of_notMem hz]
      simp only [hgE (M⁻¹ • z) hz,zero_mul,enorm_zero,zero_pow (by norm_num : (2:ℕ)≠0),le_refl]
  refine average_cell σ hσ _ _ hMeas _ _ D ?_ hD
  filter_upwards [hCells] with u hu
  letI := hFin u
  refine (H hM (μ u) hu.1 (center u) hu.2).trans ?_
  refine add_le_add le_rfl (ENNReal.rpow_le_rpow ?_ (by norm_num))
  rw [mul_assoc]
  exact mul_le_mul_right (hf u) _

end ConditionalPowers.LocalizedBandAverage
