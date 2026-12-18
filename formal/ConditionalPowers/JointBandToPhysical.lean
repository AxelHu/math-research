import ConditionalPowers.LocalizedBandAverage
import ConditionalPowers.BandModes

/-! Passing from the joint frequency/parameter estimate to the physical
averaged L¹ norm. The Fourier quantity may be represented by an
expression with a different complex phase, but its modulus is exact. -/
noncomputable section
namespace ConditionalPowers.JointBandToPhysical
open MeasureTheory Set Metric BandConvolution LocalizedTail LocalizedBandAverage
open scoped FourierTransform ENNReal
variable {U V : Type*} [MeasurableSpace U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

theorem joint_band_to_physical
    (g : SchwartzMap V ℂ) (hg : HasCompactSupport (g : V→ℂ))
    (E : Set V) (hE : MeasurableSet E) (hgE : ∀ z, z∉E → g z=0)
    (r s : ℝ) (hs : 0≤s) (N : ℕ) :
    ∃ C : ℝ≥0∞, C<∞ ∧ ∀ (M : ℝ) (_ : 0<M) (σ : Measure U) [IsFiniteMeasure σ] (_ : σ univ≤1)
      (μ : U→Measure V) (_ : ∀ u, IsFiniteMeasure (μ u))
      (center : U→V) (_ : ∀ᵐ u ∂σ, μ u univ≤1 ∧ ∀ᵐ y ∂μ u, dist y (center u)≤r/M)
      (F : V×U→ℂ) (_ : Measurable F)
      (_ : ∀ z : V×U, ‖negChar (μ z.2) (M • z.1)‖=‖F z‖)
      (D : ℝ≥0∞)
      (_ : (∫⁻ z,ENNReal.ofReal (‖F z‖^2)
        ∂((volume : Measure V).restrict ((fun z : V => M⁻¹ • z) ⁻¹' E)).prod σ)≤D),
      (∫⁻ u,∫⁻ x, ‖smoothed (dilated (𝓕⁻ (g : V→ℂ)) (M^2)) (μ u) x‖ₑ ∂volume ∂σ) ≤
        C*ENNReal.ofReal (((1+M*s)^N)⁻¹) +
        (volume (closedBall (0:V) (r+s)) * ENNReal.ofReal ((SchwartzMap.seminorm ℝ 0 0 g)^2) * D)^(1/2:ℝ) := by
  obtain ⟨C,hC,H⟩ := actual_localized_average (U:=U) g hg E hE hgE r s hs N
  refine ⟨C,hC,?_⟩
  intro M hM σ _ hσ μ hm center hc F hF he D hD
  let ν := (volume : Measure V).restrict ((fun z : V => M⁻¹ • z) ⁻¹' E)
  have ex (z : V×U) : ‖negChar (μ z.2) (M • z.1)‖ₑ^2=ENNReal.ofReal (‖F z‖^2) := by
    rw [← ofReal_norm_eq_enorm,← ENNReal.ofReal_pow (norm_nonneg _),he]
  have hG : Measurable (fun z : V×U => ‖negChar (μ z.2) (M • z.1)‖ₑ^2) := by
    simp only [ex]
    exact ((hF.norm.pow_const 2).ennreal_ofReal)
  have hflip : Measurable (fun z : U×V => ‖negChar (μ z.1) (M • z.2)‖ₑ^2) :=
    hG.comp measurable_swap
  have hM' : Measurable (fun u => ∫⁻ z, ‖negChar (μ u) (M • z)‖ₑ^2 ∂ν) :=
    hflip.lintegral_prod_right
  have hD' := hD
  change (∫⁻ z, ENNReal.ofReal (‖F z‖^2) ∂ν.prod σ)≤D at hD'
  simp_rw [← ex] at hD'
  rw [lintegral_prod_symm' _ hG] at hD'
  exact H M hM σ hσ μ hm center hc hM'.aemeasurable D hD'

end ConditionalPowers.JointBandToPhysical
