import PeakFlat.ActualLowerVolumeRate
import PeakFlat.ActualSpectrumUpperRate
import PeakFlat.FractalConcentrationInputs

/-! Exact leading spectrum coefficient conditional on the actual
localized subset-sum packing, with no assumed lower exponent. -/
noncomputable section
namespace PeakFlat.NormalizedLowerSpectrum
open MeasureTheory Measure Filter Metric Set Topology Module Finset
open PeakFlat.ActualFourierLaw PeakFlat.ActualMoment PeakFlat.Packing PeakFlat.ActualSpectrumPackingLower
  PeakFlat.ActualLowerVolumeRate PeakFlat.ActualSpectrumUpperRate PeakFlat.Rates
open scoped NNReal ENNReal RealInnerProductSpace Pointwise
open PeakFlat.ActualMeshRate PeakFlat.FractalConcentrationInputs PeakFlat.DifferenceMomentUpper
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]

def spectrumLog (ν : Measure V) (δ T : ℝ) :=
  Real.log ((volume : Measure V).real (actualSpectrum ν δ T))/Real.log T

def lowerExponent (ν : Measure V) (δ : ℝ) := liminf (spectrumLog ν δ) atTop

private theorem constant_log_quotient (C : ℝ) :
    Tendsto (fun T : ℝ=>C/Real.log T) atTop (𝓝 0) := by
  have H := tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop
  simpa only [div_eq_mul_inv,mul_zero] using H.const_mul C

omit [Nontrivial V] in
theorem spectrum_log_lower_bound (ν : Measure V) [IsProbabilityMeasure ν] {δ : ℝ} (hδ : 0<δ)
    {p : ℝ} (hp : p<0) : ∀ᶠ T : ℝ in atTop,p≤spectrumLog ν δ T := by
  obtain ⟨c,hc,hC⟩ := spectrum_has_eventual_positive_volume ν hδ
  filter_upwards [eventually_ge_atTop (2:ℝ),hC,(constant_log_quotient (Real.log c)).eventually_const_lt hp]
    with T hT hCT hT'
  exact hT'.le.trans (div_le_div_of_nonneg_right
    (Real.log_le_log hc hCT) (Real.log_nonneg (one_le_two.trans hT)))

theorem spectrum_log_upper_bound (ν : Measure V) [IsProbabilityMeasure ν] {δ : ℝ} (hδ : 0<δ) :
    ∀ᶠ T : ℝ in atTop,spectrumLog ν δ T≤(finrank ℝ V:ℝ)+1 := by
  let A := (volume : Measure V).real (ball 0 1)
  have hA : 0<A := ENNReal.toReal_pos (measure_ball_pos volume (0:V) zero_lt_one).ne'
    ((measure_mono ball_subset_closedBall).trans_lt ((isCompact_closedBall (0:V) (1:ℝ)).measure_lt_top)).ne
  obtain ⟨c,hc,hC⟩ := spectrum_has_eventual_positive_volume ν hδ
  filter_upwards [eventually_ge_atTop (2:ℝ),hC,
    (constant_log_quotient (Real.log A)).eventually_lt_const (by norm_num : (0:ℝ)<1)]
    with T hT hCT hErr
  have hT₁ := one_lt_two.trans_le hT
  have hT₀ := zero_lt_one.trans hT₁
  have H := measureReal_mono (inter_subset_left : actualSpectrum ν δ T ⊆ closedBall (0:V) T)
    (μ:=volume) ((isCompact_closedBall (0:V) T).measure_lt_top).ne
  have hBall : (volume : Measure V).real (closedBall 0 T)=T^(finrank ℝ V)*A := by
    unfold Measure.real
    rw [addHaar_closedBall_eq_addHaar_ball]
    exact volume_ball_real_scale T hT₀.le
  rw [hBall] at H
  have hLog := Real.log_le_log (hc.trans_le hCT) H
  rw [Real.log_mul (pow_ne_zero _ hT₀.ne') hA.ne',Real.log_pow] at hLog
  have hpos := Real.log_pos hT₁
  change Real.log ((volume : Measure V).real (actualSpectrum ν δ T))/Real.log T≤_
  calc
    _ ≤ ((finrank ℝ V:ℝ)*Real.log T+Real.log A)/Real.log T :=
      div_le_div_of_nonneg_right hLog hpos.le
    _ = (finrank ℝ V:ℝ)+Real.log A/Real.log T := by rw [add_div,mul_div_cancel_right₀ _ hpos.ne']
    _ ≤ (finrank ℝ V:ℝ)+1 := by linarith only [hErr]

theorem lower_le_upper_exponent (ν : Measure V) [IsProbabilityMeasure ν] {δ : ℝ} (hδ : 0<δ) :
    lowerExponent ν δ≤upperSpectrumExponent ν δ := by
  exact liminf_le_limsup
    ⟨_,eventually_map.mpr (spectrum_log_upper_bound ν hδ)⟩
    ⟨-1,eventually_map.mpr (spectrum_log_lower_bound ν hδ (by norm_num))⟩

theorem lower_exponent_from_log_tail (ν : Measure V) [IsProbabilityMeasure ν]
    {δ p : ℝ} (hδ : 0<δ) (h : ∀ q<p,∀ᶠ T : ℝ in atTop,q≤spectrumLog ν δ T) :
    p≤lowerExponent ν δ :=
  (le_liminf_iff' (isCoboundedUnder_ge_of_eventually_le atTop (spectrum_log_upper_bound ν hδ))
    ⟨-1,eventually_map.mpr (spectrum_log_lower_bound ν hδ (by norm_num))⟩).mpr h

theorem lower_normalized_actual_from_geometric_peaks (ν : Measure V) [IsProbabilityMeasure ν]
    (R : ℝ≥0) (hR : ∀ᵐ x ∂ν,‖x‖≤R) {θ : ℝ} (hθ : 0≤θ) (hθ₁ : θ<1)
    (hPack : ∀ t,0<t → t<θ → ∃ (ξ : ℕ→V) (s c : ℝ), 4≤s ∧ 4≤c ∧
      (∀ n,‖ξ n‖=c*s^n) ∧
      ∀ F : Finset ℕ,t^F.card≤‖fourier ν (position ξ F)‖) :
    ∀ q<rate θ,∀ᶠ δ : ℝ in 𝓝[>] 0,q<lowerExponent ν δ/(δ*PeakFlat.Rates.loss δ) := by
  intro q hq
  have hSmall : ∀ᶠ δ : ℝ in 𝓝[>] 0,0<δ ∧ δ<1 :=
    (show ∀ᶠ δ : ℝ in 𝓝[>] 0,0<δ from self_mem_nhdsWithin).and
      ((gt_mem_nhds (zero_lt_one : (0:ℝ)<1) : Iio (1:ℝ)∈𝓝 0).filter_mono nhdsWithin_le_nhds)
  rcases eq_or_lt_of_le hθ with hz|hθ₀
  · have hq₀ : q<0 := by simpa only [←hz,rate,PeakFlat.Rates.loss,Real.log_zero,neg_zero,inv_zero] using hq
    filter_upwards [hSmall] with δ hδ
    have H : 0≤lowerExponent ν δ :=
      lower_exponent_from_log_tail ν hδ.1 (fun _ hp=>spectrum_log_lower_bound ν hδ.1 hp)
    exact hq₀.trans_le (div_nonneg H (denominator_pos hδ.1 hδ.2).le)
  · have hleft : Tendsto rate (𝓝[<] θ) (𝓝 (rate θ)) :=
      (continuousAt_rate hθ₀ hθ₁).tendsto.mono_left nhdsWithin_le_nhds
    have htpos : ∀ᶠ t : ℝ in 𝓝[<] θ,0<t ∧ t<θ :=
      ((lt_mem_nhds hθ₀ : Ioi (0:ℝ)∈𝓝 θ).filter_mono nhdsWithin_le_nhds).and
        (show ∀ᶠ t : ℝ in 𝓝[<] θ,t<θ from self_mem_nhdsWithin)
    obtain ⟨t,⟨ht,htθ⟩,htq⟩ := (htpos.and (hleft.eventually_const_lt hq)).exists
    have ht₁ := htθ.trans hθ₁
    obtain ⟨ξ,s,c,hs,hc,hξ,Hp⟩ := hPack t ht htθ
    have hs₁ : 1<s := by linarith
    have hb : 0<1/Real.log s := div_pos zero_lt_one (Real.log_pos hs₁)
    have htL := loss_pos ht ht₁
    let d := (finrank ℝ V:ℝ)
    let M := rate t*Real.log ((1/Real.log s)*PeakFlat.Rates.loss t)-d
    have htail : Tendsto (fun δ=>rate t+M/PeakFlat.Rates.loss δ) (𝓝[>] 0) (𝓝 (rate t)) := by
      simpa only [rate,div_eq_mul_inv,mul_zero,add_zero] using
        (inv_loss_tends_zero.const_mul M).const_add (rate t)
    have hR' : ∀ᶠ δ : ℝ in 𝓝[>] 0,δ<(1/Real.log s)*PeakFlat.Rates.loss t :=
      ((gt_mem_nhds (mul_pos hb htL) : Iio ((1/Real.log s)*PeakFlat.Rates.loss t)∈𝓝 (0:ℝ))).filter_mono
        nhdsWithin_le_nhds
    filter_upwards [hSmall,hR',htail.eventually_const_lt htq] with δ hδ hrδ hqδ
    have H := lower_exponent_from_log_tail ν hδ.1
      (actual_lower_log_from_geometric_peaks ν R hR ξ hs hc ht ht₁ hδ.1
        ((div_lt_iff₀ htL).mpr hrδ) hξ Hp)
    rw [div_div_eq_mul_div] at H
    exact hqδ.trans_le (lower_normalized ht ht₁ hδ.1 hδ.2 hb H)

theorem actual_spectrum_coefficient_from_peaks_and_differences
    (ν : Measure V) [IsProbabilityMeasure ν] (R : ℝ≥0) (hR : ∀ᵐ x ∂ν,‖x‖≤R)
    {θ : ℝ} (hθ : 0≤θ) (hθ₁ : θ<1)
    (hPack : ∀ t,0<t → t<θ → ∃ (ξ : ℕ→V) (s c : ℝ), 4≤s ∧ 4≤c ∧
      (∀ n,‖ξ n‖=c*s^n) ∧ ∀ F : Finset ℕ,t^F.card≤‖fourier ν (position ξ F)‖)
    (hMom : ∀ t : ℝ,θ<t → t<1 → ∃ C>0,∀ᶠ n : ℕ in atTop,∀ s∈Ioc (0:ℝ) 1,
      (PeakFlat.FourierCollision.differenceLaw (PeakFlat.ConvolutionEntropy.convolutionPower ν (n+1))).real
        (closedBall (0:V) s)≤C*s^((finrank ℝ V:ℝ)-C*t^(2*(n+1)))) :
    Tendsto (fun δ=>lowerExponent ν δ/(δ*PeakFlat.Rates.loss δ)) (𝓝[>] 0) (𝓝 (rate θ)) ∧
    Tendsto (fun δ=>upperSpectrumExponent ν δ/(δ*PeakFlat.Rates.loss δ)) (𝓝[>] 0) (𝓝 (rate θ)) := by
  have hlo := lower_normalized_actual_from_geometric_peaks ν R hR hθ hθ₁ hPack
  have hup := normalized_spectrum_upper_from_actual_differences ν hθ hθ₁ hMom
  have hCmp : ∀ᶠ δ : ℝ in 𝓝[>] 0,lowerExponent ν δ/(δ*PeakFlat.Rates.loss δ)≤upperSpectrumExponent ν δ/(δ*PeakFlat.Rates.loss δ) := by
    filter_upwards [(show ∀ᶠ δ : ℝ in 𝓝[>] 0,0<δ from self_mem_nhdsWithin),
      ((gt_mem_nhds (zero_lt_one : (0:ℝ)<1) : Iio (1:ℝ)∈𝓝 0).filter_mono nhdsWithin_le_nhds)]
      with δ hd hd₁
    exact div_le_div_of_nonneg_right (lower_le_upper_exponent ν hd) (denominator_pos hd hd₁).le
  refine ⟨tendsto_order.mpr ⟨hlo,?_⟩,tendsto_order.mpr ⟨?_,hup⟩⟩
  · intro q hq
    filter_upwards [hCmp,hup q hq] with δ hc hp
    exact hc.trans_lt hp
  · intro q hq
    filter_upwards [hCmp,hlo q hq] with δ hc hp
    exact hp.trans_le hc

/-- The upper collision side is discharged for the actual centered IFS.
Only the subset-sum peaks on the lower side remain a structural input. -/
theorem centered_ifs_actual_spectrum_coefficient_from_peaks [CompleteSpace V] {J : ℕ}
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
      (∀ n,‖ξ n‖=c*s^n) ∧ ∀ F : Finset ℕ,t^F.card≤‖fourier ν (position ξ F)‖) :
    Tendsto (fun δ=>lowerExponent ν δ/(δ*PeakFlat.Rates.loss δ)) (𝓝[>] 0) (𝓝 (rate (peakHeight ν))) ∧
    Tendsto (fun δ=>upperSpectrumExponent ν δ/(δ*PeakFlat.Rates.loss δ)) (𝓝[>] 0) (𝓝 (rate (peakHeight ν))) := by
  have hSupp' : ∀ᵐ x ∂ν,‖x‖≤(Q:ℝ) :=
    (show ∀ᵐ x ∂ν,x∈ν.support from ν.support_mem_ae).mono hSupp
  obtain ⟨hD,hL⟩ := support_spans_from_affine ν hSpan
  have hStrict := strict_from_scaled_similarity_system ν p A w r hA hp hν ha hβ hβ₁ hLo hHi Q.2 hSupp hSpan
  apply actual_spectrum_coefficient_from_peaks_and_differences ν Q hSupp' hθ hθ₁ hPack
  intro t hθt ht₁
  obtain ⟨C,hC,H⟩ := difference_max_ball_upper ν p A w r hA hp hν ha ha₁ hβ hβ₁ hLo hHi hQ
    (show 0≤2*(Q:ℝ) by positivity) hSupp' (differenceLaw_ae_norm_le ν hSupp') hCenter hL hD hStrict
    (hθ.trans_lt hθt) hθt ht₁
  exact ⟨C,hC,H.mono (fun _ hn=>hn 0)⟩

#print axioms centered_ifs_actual_spectrum_coefficient_from_peaks
#print axioms lower_normalized_actual_from_geometric_peaks
#print axioms actual_spectrum_coefficient_from_peaks_and_differences
end PeakFlat.NormalizedLowerSpectrum
