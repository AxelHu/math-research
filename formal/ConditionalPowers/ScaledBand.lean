import ConditionalPowers.SpatialBand
import ConditionalPowers.LocalizedTail

/-! The spatial and Fourier sides of the local-band reduction for an
actual finite cell law, at the paper's scale M². -/
noncomputable section
namespace ConditionalPowers.ScaledBand
open MeasureTheory Set Metric GaussianPairs LocalizedTail BandConvolution SpatialBand
open scoped ENNReal FourierTransform RealInnerProductSpace
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- Dilation of the actual inverse Fourier kernel, including its
dimension-dependent multiplier. -/
theorem inverse_rescale (g : SchwartzMap V ℂ) {a : ℝ} (ha : 0<a) (x : V) :
    𝓕⁻ (fun ξ => g (a⁻¹ • ξ)) x =
      dilated (𝓕⁻ (g : V→ℂ)) a x := by
  let F (ξ : V) : ℂ := wave ξ (-(a • x))*g ξ
  have hE (ξ : V) : wave (a⁻¹ • ξ) (-(a • x)) = wave ξ (-x) := by
    simp only [wave,inner_neg_right,real_inner_smul_left,real_inner_smul_right]
    rw [show a * (a⁻¹ * ⟪ξ,x⟫) = ⟪ξ,x⟫ from by field_simp]
  rw [Real.fourierInv_eq']
  calc
    _ = ∫ ξ, F (a⁻¹ • ξ) := by
      apply integral_congr_ae
      filter_upwards with ξ
      dsimp only [F]
      rw [hE,smul_eq_mul,wave,inner_neg_right]
      exact congrArg (fun r : ℝ => Complex.exp ((r:ℂ)*Complex.I)*g (a⁻¹ • ξ)) (by ring)
    _ = _ := by
      rw [Measure.integral_comp_inv_smul (volume : Measure V) _ a,
        abs_of_nonneg (pow_nonneg ha.le _)]
      dsimp only [F,dilated]
      rw [← inverse_wave]
      rfl

/-- The entire localization and Plancherel passage for a finite cell
subprobability. The only remaining input for its decay is the
frequency average with the genuine characteristic function. -/
theorem local_band_reduction (g : SchwartzMap V ℂ) (hg : HasCompactSupport (g : V→ℂ))
    (r s : ℝ) (hs : 0≤s) (N : ℕ) :
    ∃ C : ℝ≥0∞, C<∞ ∧ ∀ {M : ℝ} (_ : 0<M) (μ : Measure V) [IsFiniteMeasure μ]
      (_ : μ univ≤1) (c : V) (_ : ∀ᵐ y ∂μ, dist y c≤r/M),
      (∫⁻ x, ‖smoothed (dilated (𝓕⁻ (g : V→ℂ)) (M^2)) μ x‖ₑ) ≤
        C*ENNReal.ofReal (((1+M*s)^N)⁻¹) +
        ((volume (closedBall (0:V) (r+s))) *
          ∫⁻ z, ‖g (M⁻¹ • z)*negChar μ (M • z)‖ₑ^2)^(1/2:ℝ) := by
  let ψ : SchwartzMap V ℂ := 𝓕⁻ g
  obtain ⟨C,hCf,hC⟩ := smoothed_schwartz_tail_uniform ψ N
  refine ⟨C,hCf,?_⟩
  intro M hM μ _ hprob c hμ
  let a := M^2
  have ha : 0<a := by dsimp only [a]; positivity
  let A (ξ : V) : ℂ := g (a⁻¹ • ξ)
  have hA : HasCompactSupport A := hg.comp_smul (inv_ne_zero ha.ne')
  let ga := hA.toSchwartzMap (g.smooth'.comp (by
    change ContDiff ℝ _ (fun ξ : V => a⁻¹ • ξ)
    fun_prop))
  have hag (ξ : V) : ga ξ = g (a⁻¹ • ξ) := rfl
  have he : 𝓕⁻ (ga : V→ℂ) = dilated (𝓕⁻ (g : V→ℂ)) a :=
    funext (inverse_rescale g ha)
  have hR : ∀ᵐ y ∂μ, ‖y‖≤r/M+‖c‖ := by
    filter_upwards [hμ] with y hy
    calc
      _ = dist y 0 := (dist_zero_right _).symm
      _ ≤ dist y c + dist c 0 := dist_triangle _ _ _
      _ ≤ _ := by rw [dist_zero_right]; gcongr
  obtain ⟨f,hf,hF⟩ := convolution_schwartz ga hA μ (r/M+‖c‖) hR
  let u := smoothed (dilated (𝓕⁻ (g : V→ℂ)) a) μ
  let F (ξ : V) : ℝ≥0∞ := ‖ga ξ*negChar μ ξ‖ₑ^2
  have hU : Measurable u := by
    have e : (f : V→ℂ) = u := funext fun x => by rw [hf,he]
    rw [← e]
    exact f.continuous.measurable
  have hFm : Measurable F := by
    have e : (fun ξ : V => ‖(𝓕 f : SchwartzMap V ℂ) ξ‖ₑ^2) = F :=
      funext fun ξ => by rw [hF]
    rw [← e]
    exact (𝓕 f : SchwartzMap V ℂ).continuous.measurable.enorm.pow_const 2
  have hP : (∫⁻ x, ‖u x‖ₑ^2) = ∫⁻ ξ, F ξ := by
    have E := band_plancherel_lintegral ga hA μ _ hR
    rw [he] at E
    exact E
  have hTail := hC μ c (r/M) (s/M) (div_nonneg hs hM.le) hμ a ha
  have hψ : (ψ : V→ℂ) = 𝓕⁻ (g : V→ℂ) := SchwartzMap.fourierInv_coe g
  rw [hψ,show r/M+s/M=(r+s)/M by ring,
    show a*(s/M)=M*s by dsimp only [a]; field_simp] at hTail
  have hTail' : (∫⁻ x in (closedBall c ((r+s)/M))ᶜ, ‖u x‖ₑ) ≤
      C * ENNReal.ofReal (((1+M*s)^N)⁻¹) := by
    refine hTail.trans ?_
    apply mul_le_of_le_one_right'
    exact hprob
  refine (spatial_cell u hU c (r+s) hM F hFm hP).trans ?_
  apply add_le_add hTail'
  apply le_of_eq
  congr 2
  apply lintegral_congr
  intro z
  have hv : a⁻¹ • (M • z) = M⁻¹ • z := by
    rw [smul_smul]
    congr 1
    dsimp only [a]
    field_simp
  simp only [F,hag,hv]

end ConditionalPowers.ScaledBand
