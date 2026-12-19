import PeakFlat.BinomialSpectrumAsymptotic
import PeakFlat.ActualSpectrumPackingLower
import PeakFlat.LogarithmicPackingCounts

/-! The lower leading log-volume estimate for the actual Fourier
spectrum, conditional only on the localized subset-sum peak packing. -/
noncomputable section
namespace PeakFlat.ActualLowerVolumeRate
open MeasureTheory Measure Filter Metric Set Topology Module Finset
open PeakFlat.ActualFourierLaw PeakFlat.ActualMoment PeakFlat.Packing
  PeakFlat.ActualSpectrumPackingLower PeakFlat.BinomialSpectrumAsymptotic
  PeakFlat.LogarithmicPackingCounts PeakFlat.Rates
open scoped NNReal ENNReal
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]

theorem actual_lower_log_from_geometric_peaks (ν : Measure V) [IsProbabilityMeasure ν]
    (R : ℝ≥0) (hR : ∀ᵐ x ∂ν,‖x‖≤R) (ξ : ℕ→V) {s c t δ : ℝ}
    (hs : 4≤s) (hc : 4≤c) (ht : 0<t) (ht₁ : t<1) (hδ : 0<δ)
    (hRatio : δ/loss t<1/Real.log s)
    (hξ : ∀ n,‖ξ n‖=c*s^n)
    (hPeaks : ∀ F : Finset ℕ, t^F.card≤‖fourier ν (position ξ F)‖) :
    ∀ p<(δ/loss t)*Real.log ((1/Real.log s)/(δ/loss t))-(finrank ℝ V:ℝ)*δ,
      ∀ᶠ T : ℝ in atTop,p≤Real.log ((volume : Measure V).real (actualSpectrum ν δ T))/Real.log T := by
  have hs₁ : 1<s := by linarith
  have hc₀ : 0<c := by linarith
  have hb : 0<1/Real.log s := div_pos zero_lt_one (Real.log_pos hs₁)
  have ha : 0<δ/loss t := div_pos hδ (loss_pos ht ht₁)
  obtain ⟨L,hL⟩ := fourier_lipschitz_of_bounded ν R hR
  have hgrow (n : ℕ) : 4*‖ξ n‖≤‖ξ (n+1)‖ := by
    rw [hξ,hξ,pow_succ,←mul_assoc,mul_comm 4, mul_assoc]
    -- Both sides differ only in the final growth multiplier.
    calc
      _ = (c*s^n)*4 := by ring
      _ ≤ (c*s^n)*s := mul_le_mul_of_nonneg_left hs (by positivity)
      _ = _ := by ring
  have h0 : 4≤‖ξ 0‖ := by simpa only [hξ,pow_zero,mul_one] using hc
  obtain ⟨C,hC,hPack⟩ := actual_spectrum_packing ν L hL ξ hgrow h0
  let N (X : ℝ) := centerIndex s c X+1
  let k (X : ℝ) := subsetLength t δ X
  let d := (finrank ℝ V:ℝ)*δ
  have hN := center_count_slope (c:=c) hs₁
  have hk := subset_count_slope ht ht₁ hδ
  have hNk : ∀ᶠ X : ℝ in atTop,0<k X ∧ k X≤N X := by
    let m := (δ/loss t+1/Real.log s)/2
    have hm₁ : δ/loss t<m := by dsimp [m]; linarith
    have hm₂ : m<1/Real.log s := by dsimp [m]; linarith
    filter_upwards [eventually_ge_atTop (2:ℝ),hk.eventually_lt_const hm₁,
      hN.eventually_const_lt hm₂,hk.eventually_const_lt ha] with X hX hK hN' hK₀
    have hL' := Real.log_pos (one_lt_two.trans_le hX)
    have hKK : 0<(k X:ℝ) := by
      have H := mul_pos hK₀ hL'
      simpa only [div_mul_cancel₀ _ hL'.ne'] using H
    have hKN : (k X:ℝ)≤(N X:ℝ) := by
      have H := mul_le_mul_of_nonneg_right (hK.le.trans hN'.le) hL'.le
      simpa only [div_mul_cancel₀ _ hL'.ne'] using H
    exact ⟨Nat.cast_pos.mp hKK,Nat.cast_le.mp hKN⟩
  have hVol : ∀ᶠ X : ℝ in atTop,
      C*X^(-d)*(Nat.choose (N X) (k X):ℝ)≤volume.real (actualSpectrum ν δ X) := by
    filter_upwards [eventually_ge_atTop (1:ℝ),(tendsto_rpow_neg_atTop hδ).eventually_lt_const
      (by norm_num : (0:ℝ)<1/4),center_radius_eventually hs₁ hc₀,
      subset_peak_eventually ht ht₁ hδ] with X hT hSmall hRad hp
    rw [show -d=-(finrank ℝ V:ℝ)*δ by dsimp [d]; ring]
    apply hPack X δ (centerIndex s c X) (k X) hT hSmall.le (by simpa only [hξ] using hRad)
    intro F hF
    have hcF := (mem_powersetCard.mp hF).2
    have H := hPeaks F
    rw [hcF] at H
    exact hp.trans H
  exact binomial_thickening_lower_log (fun X=>volume.real (actualSpectrum ν δ X))
    N k hC ha hb hN hk hNk hVol

#print axioms actual_lower_log_from_geometric_peaks
end PeakFlat.ActualLowerVolumeRate
