import PeakFlat.CoverExponent
import PeakFlat.LocalizedClockVolume

/-! The logarithmic count of unit balls has the same limiting coefficient
as volume. The additional dimension-times-threshold cost from the
fixed-radius net is negligible on the normalization scale. -/
noncomputable section
namespace PeakFlat.NormalizedCoverSpectrum
open MeasureTheory Measure Filter Metric Set Topology Module
open PeakFlat.ActualFourierLaw PeakFlat.ActualMoment PeakFlat.ActualMeshRate
  PeakFlat.RadiusCover PeakFlat.CoverExponent PeakFlat.NormalizedLowerSpectrum
  PeakFlat.FractalConcentrationInputs PeakFlat.DifferenceMomentUpper
  PeakFlat.ActualSpectrumPackingLower
open scoped ENNReal NNReal RealInnerProductSpace Pointwise
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
theorem normalized_cover_upper_from_actual_differences
    (ν : Measure V) [IsProbabilityMeasure ν] (L : ℝ≥0) (hL : LipschitzWith L (fourier ν)) {θ : ℝ} (hθ : 0≤θ) (h₁ : θ<1)
    (hMom : ∀ t : ℝ,θ<t → t<1 → ∃ C>0,∀ᶠ n : ℕ in atTop,∀ s∈Ioc (0:ℝ) 1,
      (PeakFlat.FourierCollision.differenceLaw (ConvolutionEntropy.convolutionPower ν (n+1))).real (closedBall (0:V) s)≤
        C*s^((finrank ℝ V:ℝ)-C*t^(2*(n+1)))) :
    ∀ q>Rates.rate θ,∀ᶠ δ : ℝ in 𝓝[>] 0,
      upperCoverExponent ν δ/(δ*Rates.loss δ)<q := by
  intro q hq
  have hlim : Tendsto Rates.rate (𝓝[>] θ) (𝓝 (Rates.rate θ)) := by
    rcases eq_or_lt_of_le hθ with h|h
    · subst θ
      simpa only [show Rates.rate 0=0 by simp [Rates.rate,Rates.loss]] using Rates.inv_loss_tends_zero
    · exact (Rates.continuousAt_rate h h₁).tendsto.mono_left nhdsWithin_le_nhds
  have hNear : ∀ᶠ t : ℝ in 𝓝[>] θ,θ<t ∧ t<1 :=
    (show ∀ᶠ t : ℝ in 𝓝[>] θ,θ<t from self_mem_nhdsWithin).and
      ((gt_mem_nhds h₁ : Iio (1:ℝ)∈𝓝 θ).filter_mono nhdsWithin_le_nhds)
  obtain ⟨t,ht,hq'⟩ := (hNear.and (hlim.eventually_lt_const hq)).exists
  obtain ⟨C,hC,H⟩ := hMom t ht.1 ht.2
  obtain ⟨n₀,hn₀⟩ := eventually_atTop.mp H
  let m₀ := n₀+1
  have hExpo (δ : ℝ) (hδ : 0<δ) (m : ℕ) (hm : m₀≤m) :
      upperCoverExponent ν δ≤2*(m:ℝ)*δ+C*t^(2*m)+(finrank ℝ V:ℝ)*δ := by
    cases m with
    | zero => exact False.elim (by omega)
    | succ n =>
      have hn : n₀≤n := by change n₀+1≤n+1 at hm; omega
      have H' := upper_cover_exponent_from_collisions ν (n+1) L hL C (C*t^(2*(n+1))) hC.le hδ
        (fun s hs hs₁=>hn₀ n hn s ⟨hs,hs₁⟩)
      linarith only [H']
  have hSmall : ∀ᶠ δ : ℝ in 𝓝[>] 0,0<δ ∧ δ<1 :=
    (show ∀ᶠ δ : ℝ in 𝓝[>] 0,0<δ from self_mem_nhdsWithin).and
      ((gt_mem_nhds (zero_lt_one : (0:ℝ)<1) : Iio (1:ℝ)∈𝓝 0).filter_mono nhdsWithin_le_nhds)
  have hlim' : Tendsto (fun δ=>Rates.rate t+(2*(m₀:ℝ)+2+C+(finrank ℝ V:ℝ))/Rates.loss δ)
      (𝓝[>] (0:ℝ)) (𝓝 (Rates.rate t)) := by
    simpa only [Rates.rate,div_eq_mul_inv,mul_zero,add_zero] using
      (Rates.inv_loss_tends_zero.const_mul (2*(m₀:ℝ)+2+C+(finrank ℝ V:ℝ))).const_add (Rates.rate t)
  filter_upwards [hSmall,hlim'.eventually_lt_const hq'] with δ hδ hres
  exact (Rates.moment_optimized (hθ.trans_lt ht.1) ht.2 hδ.1 hδ.2 hC.le m₀ (hExpo δ hδ.1)).trans_lt hres


theorem normalized_cover_of_volume_and_collisions
    (ν : Measure V) [IsProbabilityMeasure ν] (L : ℝ≥0) (hL : LipschitzWith L (fourier ν))
    {θ : ℝ} (hθ : 0≤θ) (hθ₁ : θ<1)
    (hVolume : Tendsto (fun δ=>lowerExponent ν δ/(δ*PeakFlat.Rates.loss δ))
        (𝓝[>] 0) (𝓝 (PeakFlat.Rates.rate θ)))
    (hMom : ∀ t : ℝ,θ<t → t<1 → ∃ C>0,∀ᶠ n : ℕ in atTop,∀ s∈Ioc (0:ℝ) 1,
      (PeakFlat.FourierCollision.differenceLaw (PeakFlat.ConvolutionEntropy.convolutionPower ν (n+1))).real
        (closedBall (0:V) s)≤C*s^((finrank ℝ V:ℝ)-C*t^(2*(n+1)))) :
    Tendsto (fun δ=>lowerCoverExponent ν δ/(δ*PeakFlat.Rates.loss δ))
      (𝓝[>] 0) (𝓝 (PeakFlat.Rates.rate θ)) ∧
    Tendsto (fun δ=>upperCoverExponent ν δ/(δ*PeakFlat.Rates.loss δ))
      (𝓝[>] 0) (𝓝 (PeakFlat.Rates.rate θ)) := by
  have hsmall : ∀ᶠ δ : ℝ in 𝓝[>] 0,0<δ ∧ δ<1 :=
    (show ∀ᶠ δ : ℝ in 𝓝[>] 0,0<δ from self_mem_nhdsWithin).and
      ((gt_mem_nhds (zero_lt_one : (0:ℝ)<1) : Iio (1:ℝ)∈𝓝 0).filter_mono nhdsWithin_le_nhds)
  have hcmp : ∀ᶠ δ : ℝ in 𝓝[>] 0,
      lowerExponent ν δ/(δ*PeakFlat.Rates.loss δ)≤lowerCoverExponent ν δ/(δ*PeakFlat.Rates.loss δ) ∧
      lowerCoverExponent ν δ/(δ*PeakFlat.Rates.loss δ)≤upperCoverExponent ν δ/(δ*PeakFlat.Rates.loss δ) := by
    filter_upwards [hsmall] with δ hδ
    have h₀ := (PeakFlat.Rates.denominator_pos hδ.1 hδ.2).le
    exact ⟨div_le_div_of_nonneg_right (lower_volume_le_lower_cover ν hδ.1) h₀,
      div_le_div_of_nonneg_right (lower_cover_le_upper ν hδ.1) h₀⟩
  have hup := normalized_cover_upper_from_actual_differences ν L hL hθ hθ₁ hMom
  refine ⟨tendsto_order.mpr ⟨?_,?_⟩,tendsto_order.mpr ⟨?_,hup⟩⟩
  · intro q hq
    filter_upwards [hVolume.eventually_const_lt hq,hcmp] with δ h₁ h₂ using h₁.trans_le h₂.1
  · intro q hq
    filter_upwards [hup q hq,hcmp] with δ h₁ h₂ using h₂.2.trans_lt h₁
  · intro q hq
    filter_upwards [hVolume.eventually_const_lt hq,hcmp] with δ h₁ h₂ using h₁.trans_le (h₂.1.trans h₂.2)

theorem centered_ifs_unit_cover_from_geometric_peaks [CompleteSpace V] {J : ℕ}
    (ν : Measure V) [IsProbabilityMeasure ν]
    (p : Fin J→ℝ≥0∞) (A : Fin J→V→L[ℝ] V) (w : Fin J→V) (r : Fin J→ℝ)
    (hA : ∀ j,PeakFlat.ScaledSimilarityClosure.adjointRatio (A j) (r j))
    (hp : ∀ j,p j≠⊤) (hν : ν=∑ j,p j • ν.map (fun x=>A j x+w j))
    {a β : ℝ} (ha : 0<a) (ha₁ : a≤1) (hβ : 0≤β) (hβ₁ : β<1)
    (hLo : ∀ j,a≤r j) (hHi : ∀ j,r j≤β)
    {Q : ℝ≥0} (hQ : 0<Q) (hSupp : ∀ x∈ν.support,‖x‖≤(Q:ℝ))
    (hCenter : ∀ v : V,(∫ x,inner ℝ v x ∂ν)=0)
    (hSpan : affineSpan ℝ ν.support=⊤)
    (hθ : 0≤peakHeight ν) (hθ₁ : peakHeight ν<1)
    (hPack : ∀ t,0<t → t<peakHeight ν → ∃ (ξ : ℕ→V) (s c : ℝ), 4≤s ∧ 4≤c ∧
      (∀ n,‖ξ n‖=c*s^n) ∧ ∀ F : Finset ℕ,t^F.card≤‖fourier ν (PeakFlat.Packing.position ξ F)‖) :
    Tendsto (fun δ=>lowerCoverExponent ν δ/(δ*PeakFlat.Rates.loss δ))
      (𝓝[>] 0) (𝓝 (PeakFlat.Rates.rate (peakHeight ν))) ∧
    Tendsto (fun δ=>upperCoverExponent ν δ/(δ*PeakFlat.Rates.loss δ))
      (𝓝[>] 0) (𝓝 (PeakFlat.Rates.rate (peakHeight ν))) := by
  have hSupp' : ∀ᵐ x ∂ν,‖x‖≤(Q:ℝ) :=
    (show ∀ᵐ x ∂ν,x∈ν.support from ν.support_mem_ae).mono hSupp
  obtain ⟨L,hL⟩ := fourier_lipschitz_of_bounded ν Q hSupp'
  have hVol := (centered_ifs_actual_spectrum_coefficient_from_peaks ν p A w r hA hp hν
    ha ha₁ hβ hβ₁ hLo hHi hQ hSupp hCenter hSpan hθ hθ₁ hPack).1
  refine normalized_cover_of_volume_and_collisions ν L hL hθ hθ₁ hVol ?_
  intro t ht hu
  obtain ⟨hD,hL⟩ := support_spans_from_affine ν hSpan
  have hStrict := strict_from_scaled_similarity_system ν p A w r hA hp hν ha hβ hβ₁ hLo hHi Q.2 hSupp hSpan
  obtain ⟨C,hC,H⟩ := difference_max_ball_upper ν p A w r hA hp hν ha ha₁ hβ hβ₁ hLo hHi hQ
    (show 0≤2*(Q:ℝ) by positivity) hSupp' (differenceLaw_ae_norm_le ν hSupp') hCenter hL hD hStrict
    (hθ.trans_lt ht) ht hu
  exact ⟨C,hC,H.mono (fun _ hn=>hn 0)⟩

#print axioms centered_ifs_unit_cover_from_geometric_peaks
#print axioms normalized_cover_of_volume_and_collisions
end PeakFlat.NormalizedCoverSpectrum
