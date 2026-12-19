import ConditionalPowers.TransverseOperator
import ConditionalPowers.StoppedCellPhase

/-! Pulling the transverse operator back to the true parameter law
allows a second unit-modulus prefix phase, independent of the
parameter but varying with frequency. -/
noncomputable section
universe uPrefix
namespace ConditionalPowers.PullbackTransverse
open MeasureTheory Set Metric OperatorDecay GaussianPairs PowerExpansion DyadicEnergy TransverseOperator FourierSampling
open scoped ENNReal
variable {V W Y I : Type*} [MeasurableSpace W] [Fintype I]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasurableSpace Y] [BorelSpace Y]

theorem pullback_transverse_over_prefixes (n : ℕ) (hn : 1≤n)
    (R Q : ℝ) (hR : 0≤R) (hQ : 0<Q)
    (A B : ℝ≥0∞) (hAf : A<∞) (hBf : B<∞) (α η : ℝ) :
    ∃ Γ : ℝ, 0<Γ ∧ ∀ (I : Type uPrefix) [Fintype I] (M : ℝ) (_ : 1≤M)
      (p : I→ℝ) (_ : ∀ i,0≤p i) (_ : ∑ i,p i≤1)
      (Z : I→Y) (_ : ∀ i,‖Z i‖≤R)
      (_ : ∀ z, atomic (fun v : Fin n→I => ENNReal.ofReal (powerWeight p v))
        (powerPosition Z) (closedBall z M⁻¹)≤A*ENNReal.ofReal (M^(-(Module.finrank ℝ Y:ℝ)+η)))
      (σ : Measure W) [IsFiniteMeasure σ] (_ : σ univ≤1)
      (obs : V→W→Y) (_ : ∀ ξ, Measurable (obs ξ))
      (phase : V→I→ℂ) (_ : ∀ ξ i, ‖phase ξ i‖=1)
      (ξ : V) (_ : ∀ᵐ u ∂σ, ‖obs ξ u‖≤Q)
      (_ : ∀ y, σ.map (obs ξ) (closedBall y M⁻¹)≤B*ENNReal.ofReal (M^(-α)))
      (f : I→ℂ),
      (∫ u, ‖applyKernel p (fun u i => wave (M • obs ξ u) (Z i)*phase ξ i) f u‖^2 ∂σ) ≤
        (Γ*M^(-((α-η)/(2*n))))*sigma p f := by
  obtain ⟨Γ,hΓ,H⟩ := transverse_fourier_operator_over_prefixes (V:=Y) n hn R Q hR hQ A B hAf hBf α η
  refine ⟨Γ,hΓ,?_⟩
  intro I _ M hM p hp hp1 Z hZ hA σ _ hσ obs hobs phase hphase ξ hRσ hB f
  let ω := σ.map (obs ξ)
  let F (i : I) := phase ξ i*f i
  have hω : ω univ≤1 := by
    dsimp only [ω]
    rw [Measure.map_apply (hobs ξ) MeasurableSet.univ,Set.preimage_univ]
    exact hσ
  have hQω : ∀ᵐ a ∂ω, ‖a‖≤Q :=
    (ae_map_iff (hobs ξ).aemeasurable (measurableSet_le continuous_norm.measurable measurable_const)).mpr hRσ
  have hK : Continuous (fun a : Y => ‖∑ i, (p i:ℂ)*F i*wave (M • a) (Z i)‖^2) := by
    apply Continuous.pow
    apply Continuous.norm
    apply continuous_finset_sum
    intro i _
    exact continuous_const.mul ((continuous_wave (Z i)).comp (continuous_const.smul continuous_id))
  have h := H I M hM p hp hp1 Z hZ ω hω hQω hA hB F
  rw [integral_map (hobs ξ).aemeasurable hK.measurable.aestronglyMeasurable] at h
  have hF (i : I) : ‖F i‖=‖f i‖ := by dsimp only [F]; rw [norm_mul,hphase,one_mul]
  simp_rw [hF] at h
  unfold applyKernel
  refine le_trans (le_of_eq ?_) h
  apply integral_congr_ae
  filter_upwards with u
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  dsimp only [F]
  ring

/-- Specialization to one fixed finite prefix alphabet. -/
theorem pullback_transverse (n : ℕ) (hn : 1≤n)
    (R Q : ℝ) (hR : 0≤R) (hQ : 0<Q)
    (A B : ℝ≥0∞) (hAf : A<∞) (hBf : B<∞) (α η : ℝ) :
    ∃ Γ : ℝ, 0<Γ ∧ ∀ (M : ℝ) (_ : 1≤M)
      (p : I→ℝ) (_ : ∀ i,0≤p i) (_ : ∑ i,p i≤1)
      (Z : I→Y) (_ : ∀ i,‖Z i‖≤R)
      (_ : ∀ z, atomic (fun v : Fin n→I => ENNReal.ofReal (powerWeight p v))
        (powerPosition Z) (closedBall z M⁻¹)≤A*ENNReal.ofReal (M^(-(Module.finrank ℝ Y:ℝ)+η)))
      (σ : Measure W) [IsFiniteMeasure σ] (_ : σ univ≤1)
      (obs : V→W→Y) (_ : ∀ ξ, Measurable (obs ξ))
      (phase : V→I→ℂ) (_ : ∀ ξ i, ‖phase ξ i‖=1)
      (ξ : V) (_ : ∀ᵐ u ∂σ, ‖obs ξ u‖≤Q)
      (_ : ∀ y, σ.map (obs ξ) (closedBall y M⁻¹)≤B*ENNReal.ofReal (M^(-α)))
      (f : I→ℂ),
      (∫ u, ‖applyKernel p (fun u i => wave (M • obs ξ u) (Z i)*phase ξ i) f u‖^2 ∂σ) ≤
        (Γ*M^(-((α-η)/(2*n))))*sigma p f := by
  obtain ⟨Γ,hΓ,H⟩ := pullback_transverse_over_prefixes (V:=V) (W:=W) (Y:=Y) n hn R Q hR hQ A B hAf hBf α η
  exact ⟨Γ,hΓ,H I⟩

end ConditionalPowers.PullbackTransverse
