import ConditionalPowers.UniformScale
import ConditionalPowers.BallCover

/-! The fixed-scale Fourier moment on actual frequency-rescaled target
and finite prefix laws. The source input here is the original cap at
radius M⁻¹, not a cap at a larger Gaussian radius. -/
noncomputable section
universe uPrefix
namespace ConditionalPowers.TransverseMoment

open MeasureTheory Metric Set GaussianPairs PowerExpansion ActualSampling FourierSampling
open BallCover DyadicEnergy UniformScale
open scoped ENNReal NNReal FourierTransform
variable {V I : Type*} [Fintype I] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

def rescale (M : ℝ) (ω : Measure V) : Measure V := ω.map (M • ·)

omit [FiniteDimensional ℝ V] in
theorem rescale_ball (ω : Measure V) {M : ℝ} (hM : 0<M) (y : V) :
    rescale M ω (closedBall y 1) = ω (closedBall (M⁻¹ • y) M⁻¹) := by
  unfold rescale
  rw [Measure.map_apply (by fun_prop) isClosed_closedBall.measurableSet]
  congr 1
  ext x
  change dist (M • x) y≤1 ↔ dist x (M⁻¹ • y)≤M⁻¹
  have hEq : M • x-y = M • (x-M⁻¹ • y) := by
    rw [smul_sub,smul_smul,mul_inv_cancel₀ hM.ne',one_smul]
  rw [dist_eq_norm,dist_eq_norm,hEq,norm_smul_of_nonneg hM.le,
    ← one_div M,mul_comm M]
  exact (le_div_iff₀ hM).symm

omit [FiniteDimensional ℝ V] in
theorem rescale_support (ω : Measure V) {M Q : ℝ} (hM : 0<M)
    (h : ∀ᵐ x ∂ω, ‖x‖≤Q) : ∀ᵐ ξ ∂rescale M ω, ‖ξ‖≤Q*M := by
  unfold rescale
  rw [ae_map_iff (by fun_prop)
    (isClosed_le continuous_norm continuous_const).measurableSet]
  refine h.mono fun x hx => ?_
  rw [norm_smul_of_nonneg hM.le,mul_comm Q]
  exact mul_le_mul_of_nonneg_left hx hM.le

theorem enlarge_physical_cap (μ : Measure V) {M : ℝ} (hM : 0<M)
    (r : ℝ≥0) (A : ℝ≥0∞) (hA : ∀ z, μ (closedBall z M⁻¹) ≤ A) (z : V) :
    μ (closedBall z ((r:ℝ)/M)) ≤ ENNReal.ofReal ((1+2*(r:ℝ))^Module.finrank ℝ V)*A := by
  let ρ : ℝ≥0 := ⟨M⁻¹,inv_nonneg.mpr hM.le⟩
  have hρ : 0<ρ := inv_pos.mpr hM
  have h := measure_closedBall_enlarge μ z ((r:ℝ)/M) (by positivity) ρ hρ A hA
  have e : 2*((r:ℝ)/M)/(ρ:ℝ) = 2*(r:ℝ) := by dsimp [ρ]; field_simp
  simpa only [e] using h

omit [Fintype I] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem support_power_position (Z : I → V) (n : ℕ) {R : ℝ} (h : ∀ i, ‖Z i‖≤R)
    (v : Fin n → I) : ‖powerPosition Z v‖ ≤ n*R := by
  unfold powerPosition
  calc
    _ ≤ ∑ i, ‖Z (v i)‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin n, R := Finset.sum_le_sum fun i _ => h (v i)
    _ = _ := by simp [nsmul_eq_mul]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem weighted_amplitude_eq (p : I → ℝ) (Z : I → V) (f : I → ℂ) (ξ : V) :
    (∑ i, (p i:ℂ)*f i*wave ξ (Z i)) = amplitude (fun i => (p i:ℂ)*f i) Z ξ := rfl

/-- High moment with uniform coefficients on a physical ball cap at
radius M⁻¹ and with the target in its original unscaled coordinates. -/
theorem transverse_high_moment_over_prefixes (n : ℕ) (R Q : ℝ) (hR : 0≤R) (hQ : 0<Q)
    (A B : ℝ≥0∞) (hAf : A<∞) (hBf : B<∞) (α η : ℝ) :
    ∃ C : ℝ, 0<C ∧ ∀ (I : Type uPrefix) [Fintype I] (M : ℝ) (_ : 1≤M)
      (p : I → ℝ) (_ : ∀ i,0≤p i) (_ : ∑ i,p i≤1)
      (Z : I → V) (_ : ∀ i,‖Z i‖≤R)
      (ω : Measure V) [IsFiniteMeasure ω] (_ : ω univ≤1)
      (_ : ∀ᵐ a ∂ω, ‖a‖≤Q)
      (_ : ∀ z, atomic (fun v : Fin n → I => ENNReal.ofReal (powerWeight p v))
        (powerPosition Z) (closedBall z M⁻¹) ≤ A*ENNReal.ofReal (M^(-(Module.finrank ℝ V:ℝ)+η)))
      (_ : ∀ y, ω (closedBall y M⁻¹) ≤ B*ENNReal.ofReal (M^(-α)))
      (f : I → ℂ) (_ : ∀ i,‖f i‖≤1),
      (∫ a, ‖(∑ i, (p i:ℂ)*f i*wave (M • a) (Z i))^n‖^2 ∂ω) ≤ C*M^(η-α) := by
  obtain ⟨r,hr,hratio⟩ := exists_source_shell_ratio (Module.finrank ℝ V)
  let A' := ENNReal.ofReal ((1+2*(r:ℝ))^Module.finrank ℝ V)*A
  have hA' : A'<∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hAf
  obtain ⟨g,hg⟩ := exists_cutoff_kernel (V:=V) (1+n*R) (by positivity)
  obtain ⟨k,hk⟩ := exists_nat_gt (α-η)
  obtain ⟨D,T,hD,hT,H⟩ :=
    transverse_uniform_band_over_prefixes (V:=V) g Q hQ r hr hratio A' B hA' hBf k
  let C := D.toReal+T.toReal+1
  refine ⟨C,by positivity,?_⟩
  intro I _ M hM p hp hp1 Z hZ ω _ hω1 hωQ hA hB f hf
  have hMm : 0<M := by linarith
  let Ω := rescale M ω
  have hcont : Continuous (fun v : V => M • v) := continuous_const.smul continuous_id
  letI : IsFiniteMeasure Ω := by dsimp [Ω,rescale]; infer_instance
  have hΩ1 : Ω univ ≤ 1 := by
    simpa only [Ω,rescale,Measure.map_apply hcont.measurable MeasurableSet.univ,preimage_univ] using hω1
  have hG (v : Fin n → I) : 𝓕 (g : V → ℂ) (-powerPosition Z v)=1 := by
    apply hg
    rw [norm_neg]
    exact (support_power_position Z n hZ v).trans (by linarith)
  have hA₂ (z : V) := enlarge_physical_cap _ hMm r _ hA z
  have hMom := H I M hMm α η Ω hΩ1 p hp hp1 f hf Z n hG
    (fun z => (hA₂ z).trans_eq (by dsimp [A']; ac_rfl))
    (fun y => (rescale_ball ω hMm y).le.trans (hB _))
    (rescale_support ω hMm hωQ)
  let F (ξ : V) := ‖(amplitude (fun i => (p i:ℂ)*f i) Z ξ)^n‖^2
  have hMeas : Continuous F := (((continuous_amplitude (fun i => (p i:ℂ)*f i) Z).pow n).norm.pow 2)
  have hint : Integrable F Ω := by
    refine Integrable.of_bound hMeas.stronglyMeasurable.aestronglyMeasurable
      (((∑ i, ‖(p i:ℂ)*f i‖)^n)^2) (Filter.Eventually.of_forall fun ξ => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    rw [norm_pow]
    exact pow_le_pow_left₀ (by positivity)
      (pow_le_pow_left₀ (norm_nonneg _) (amplitude_norm_le _ Z ξ) n) 2
  have hF₀ : 0 ≤ᵐ[Ω] F := Filter.Eventually.of_forall fun _ => sq_nonneg _
  have hMom' : (∫ ξ, F ξ ∂Ω) ≤ D.toReal * M^(η-α) + T.toReal * (M^k)⁻¹ := by
    simp_rw [weighted_amplitude_eq p Z f] at hMom
    rw [← ofReal_integral_eq_lintegral_ofReal hint hF₀] at hMom
    have hrhs : D*ENNReal.ofReal (M^(η-α)) + T*ENNReal.ofReal ((M^k)⁻¹) ≠ ∞ :=
      (ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top hD ENNReal.ofReal_lt_top,
        ENNReal.mul_lt_top hT ENNReal.ofReal_lt_top⟩).ne
    have hx := ENNReal.toReal_mono hrhs hMom
    rwa [ENNReal.toReal_ofReal (integral_nonneg_of_ae hF₀),
      ENNReal.toReal_add (ENNReal.mul_lt_top hD ENNReal.ofReal_lt_top).ne
        (ENNReal.mul_lt_top hT ENNReal.ofReal_lt_top).ne,
      ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal (by positivity)] at hx
  have hE : (∫ ξ, F ξ ∂Ω) = ∫ a, F (M • a) ∂ω :=
    integral_map hcont.measurable.aemeasurable hMeas.stronglyMeasurable.aestronglyMeasurable
  have hTail : (M^k)⁻¹ ≤ M^(η-α) := by
    rw [← Real.rpow_natCast,← Real.rpow_neg hMm.le]
    exact Real.rpow_le_rpow_of_exponent_le hM (by linarith)
  simp_rw [weighted_amplitude_eq p Z f]
  rw [← hE]
  calc
    _ ≤ D.toReal * M^(η-α) + T.toReal*(M^k)⁻¹ := hMom'
    _ ≤ C*M^(η-α) := by
      dsimp [C]
      linarith [mul_le_mul_of_nonneg_left hTail (ENNReal.toReal_nonneg (a:=T)),
        show 0≤M^(η-α) by positivity]

/-- Specialization to one fixed finite prefix alphabet. -/
theorem transverse_high_moment (n : ℕ) (R Q : ℝ) (hR : 0≤R) (hQ : 0<Q)
    (A B : ℝ≥0∞) (hAf : A<∞) (hBf : B<∞) (α η : ℝ) :
    ∃ C : ℝ, 0<C ∧ ∀ (M : ℝ) (_ : 1≤M)
      (p : I → ℝ) (_ : ∀ i,0≤p i) (_ : ∑ i,p i≤1)
      (Z : I → V) (_ : ∀ i,‖Z i‖≤R)
      (ω : Measure V) [IsFiniteMeasure ω] (_ : ω univ≤1)
      (_ : ∀ᵐ a ∂ω, ‖a‖≤Q)
      (_ : ∀ z, atomic (fun v : Fin n → I => ENNReal.ofReal (powerWeight p v))
        (powerPosition Z) (closedBall z M⁻¹) ≤ A*ENNReal.ofReal (M^(-(Module.finrank ℝ V:ℝ)+η)))
      (_ : ∀ y, ω (closedBall y M⁻¹) ≤ B*ENNReal.ofReal (M^(-α)))
      (f : I → ℂ) (_ : ∀ i,‖f i‖≤1),
      (∫ a, ‖(∑ i, (p i:ℂ)*f i*wave (M • a) (Z i))^n‖^2 ∂ω) ≤ C*M^(η-α) := by
  obtain ⟨C,hC,H⟩ := transverse_high_moment_over_prefixes (V:=V) n R Q hR hQ A B hAf hBf α η
  exact ⟨C,hC,H I⟩

end ConditionalPowers.TransverseMoment
