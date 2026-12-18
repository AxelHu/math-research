import PeakFlat.ActualMoment
import PeakFlat.Rates
import Mathlib.Tactic

/-! Pass from the genuine difference small-ball estimate to the
actual large-spectrum volume exponent. -/
noncomputable section
namespace PeakFlat.ActualSpectrumUpperRate
open MeasureTheory Measure Filter Metric Set Topology Module
open ActualFourierLaw LowPassSchwartz ActualMoment FourierCollision
open scoped ENNReal

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

def upperSpectrumExponent (ν : Measure V) (δ : ℝ) : ℝ :=
  limsup (fun T : ℝ=>Real.log ((volume : Measure V).real (actualSpectrum ν δ T))/Real.log T) atTop

theorem spectrum_has_eventual_positive_volume (ν : Measure V) [IsProbabilityMeasure ν]
    {δ : ℝ} (hδ : 0<δ) :
    ∃ c>0,∀ᶠ T : ℝ in atTop,c≤(volume : Measure V).real (actualSpectrum ν δ T) := by
  have hOpen : IsOpen {ξ : V | (1/2:ℝ)<‖fourier ν ξ‖} :=
    isOpen_lt continuous_const (fourier_continuous ν).norm
  have h0 : (0:V)∈{ξ : V | (1/2:ℝ)<‖fourier ν ξ‖} := by
    change (1/2:ℝ)<‖fourier ν (0:V)‖
    norm_num [ActualFourierLaw.fourier,charFun_zero]
  obtain ⟨r,hr,hrS⟩ := Metric.isOpen_iff.mp hOpen 0 h0
  have hBall : (volume : Measure V) (ball 0 r) < ⊤ :=
    (measure_mono ball_subset_closedBall).trans_lt ((isCompact_closedBall (0:V) r).measure_lt_top)
  have hc : 0<(volume : Measure V).real (ball 0 r) :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 hr).ne' hBall.ne
  refine ⟨_,hc,?_⟩
  filter_upwards [eventually_ge_atTop r,(tendsto_rpow_neg_atTop hδ).eventually_lt_const (by norm_num : (0:ℝ)<1/2)]
    with T hT hDecay
  refine measureReal_mono (fun x hx=>?_ ) ?_
  · exact ⟨mem_closedBall_zero_iff.mpr ((mem_ball_zero_iff.mp hx).le.trans hT),
      hDecay.trans (hrS hx)⟩
  · exact ((measure_mono (inter_subset_left : actualSpectrum ν δ T ⊆ closedBall (0:V) T)).trans_lt
      ((isCompact_closedBall (0:V) T).measure_lt_top)).ne

theorem upper_spectrum_exponent_of_power_bound (ν : Measure V) [IsProbabilityMeasure ν]
    {δ B p : ℝ} (hδ : 0<δ) (hB : 0≤B)
    (hPower : ∀ T≥1,(volume : Measure V).real (actualSpectrum ν δ T)≤B*T^p) :
    upperSpectrumExponent ν δ≤p := by
  let S (T : ℝ) := (volume : Measure V).real (actualSpectrum ν δ T)
  let f (T : ℝ) := Real.log (S T)/Real.log T
  obtain ⟨c,hc,hC⟩ := spectrum_has_eventual_positive_volume ν hδ
  have hInv : Tendsto (fun T : ℝ=>(Real.log T)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop
  have hConst (L : ℝ) : Tendsto (fun T : ℝ=>L/Real.log T) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero] using hInv.const_mul L
  have hLow : ∀ᶠ T : ℝ in atTop,-1≤f T := by
    filter_upwards [eventually_ge_atTop (2:ℝ),hC,(hConst (Real.log c)).eventually_const_lt (by norm_num : (-1:ℝ)<0)]
      with T hT hCT hT'
    exact hT'.le.trans (div_le_div_of_nonneg_right
      (Real.log_le_log hc hCT) (Real.log_nonneg (one_le_two.trans hT)))
  have hUp (q : ℝ) (hq : p<q) : ∀ᶠ T : ℝ in atTop,f T≤q := by
    filter_upwards [eventually_ge_atTop (2:ℝ),hC,
      (hConst (Real.log (B+1))).eventually_lt_const (sub_pos.mpr hq)]
      with T hT hCT hErr
    have hT₁ : 1<T := one_lt_two.trans_le hT
    have hS : 0<S T := hc.trans_le hCT
    have hS' : S T≤(B+1)*T^p :=
      (hPower T hT₁.le).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
        (Real.rpow_nonneg (by linarith only [hT]) _))
    have hLog := Real.log_le_log hS hS'
    rw [Real.log_mul (by positivity) (Real.rpow_pos_of_pos (zero_lt_one.trans hT₁) _).ne',
      Real.log_rpow (zero_lt_one.trans hT₁)] at hLog
    have hLogT := Real.log_pos hT₁
    change Real.log (S T)/Real.log T≤q
    calc
      _ ≤ (Real.log (B+1)+p*Real.log T)/Real.log T := div_le_div_of_nonneg_right hLog hLogT.le
      _ = p+Real.log (B+1)/Real.log T := by rw [add_div,mul_div_cancel_right₀ _ hLogT.ne',add_comm]
      _ ≤ q := by linarith only [hErr]
  have hCobdd := isCoboundedUnder_le_of_eventually_le atTop hLow
  have hBdd : IsBoundedUnder (·≤·) (atTop : Filter ℝ) f := by
    exact ⟨p+1,eventually_map.mpr (hUp (p+1) (by linarith))⟩
  exact (limsup_le_iff' hCobdd hBdd).mpr hUp

theorem upper_spectrum_exponent_from_collisions
    (ν : Measure V) [IsProbabilityMeasure ν] (m : ℕ) (C ε : ℝ)
    (hC : 0≤C) {δ : ℝ} (hδ : 0<δ)
    (hSmall : ∀ r : ℝ,0<r → r≤1 →
      (differenceLaw (ConvolutionEntropy.convolutionPower ν m)).real (closedBall (0:V) r)≤
        C*r^((finrank ℝ V:ℝ)-ε)) :
    upperSpectrumExponent ν δ≤ε+2*(m:ℝ)*δ := by
  obtain ⟨B,hB,h⟩ := fourier_large_spectrum_from_collision ν m C ε δ hC hSmall
  exact upper_spectrum_exponent_of_power_bound ν hδ hB h

theorem normalized_spectrum_upper_from_actual_differences
    (ν : Measure V) [IsProbabilityMeasure ν] {θ : ℝ} (hθ : 0≤θ) (h₁ : θ<1)
    (hMom : ∀ t : ℝ,θ<t → t<1 → ∃ C>0,∀ᶠ n : ℕ in atTop,∀ s∈Ioc (0:ℝ) 1,
      (differenceLaw (ConvolutionEntropy.convolutionPower ν (n+1))).real (closedBall (0:V) s)≤
        C*s^((finrank ℝ V:ℝ)-C*t^(2*(n+1)))) :
    ∀ q>Rates.rate θ,∀ᶠ δ : ℝ in 𝓝[>] 0,
      upperSpectrumExponent ν δ/(δ*Rates.loss δ)<q := by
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
      upperSpectrumExponent ν δ≤2*(m:ℝ)*δ+C*t^(2*m)+0*δ := by
    cases m with
    | zero => exact False.elim (by omega)
    | succ n =>
      have hn : n₀≤n := by change n₀+1≤n+1 at hm; omega
      have H' := upper_spectrum_exponent_from_collisions ν (n+1) C (C*t^(2*(n+1))) hC.le hδ
        (fun s hs hs₁=>hn₀ n hn s ⟨hs,hs₁⟩)
      simpa only [zero_mul,add_zero,zero_add,add_comm] using H'
  have hSmall : ∀ᶠ δ : ℝ in 𝓝[>] 0,0<δ ∧ δ<1 :=
    (show ∀ᶠ δ : ℝ in 𝓝[>] 0,0<δ from self_mem_nhdsWithin).and
      ((gt_mem_nhds (zero_lt_one : (0:ℝ)<1) : Iio (1:ℝ)∈𝓝 0).filter_mono nhdsWithin_le_nhds)
  have hlim' : Tendsto (fun δ=>Rates.rate t+(2*(m₀:ℝ)+2+C+0)/Rates.loss δ)
      (𝓝[>] (0:ℝ)) (𝓝 (Rates.rate t)) := by
    simpa only [Rates.rate,div_eq_mul_inv,mul_zero,add_zero] using
      (Rates.inv_loss_tends_zero.const_mul (2*(m₀:ℝ)+2+C+0)).const_add (Rates.rate t)
  filter_upwards [hSmall,hlim'.eventually_lt_const hq'] with δ hδ hres
  exact (Rates.moment_optimized (hθ.trans_lt ht.1) ht.2 hδ.1 hδ.2 hC.le m₀ (hExpo δ hδ.1)).trans_lt hres

#print axioms upper_spectrum_exponent_from_collisions
#print axioms normalized_spectrum_upper_from_actual_differences
end PeakFlat.ActualSpectrumUpperRate
