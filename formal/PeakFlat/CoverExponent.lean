import PeakFlat.CoverFourierPower

/-! Pass between actual logarithmic unit-cover exponents and real volume. -/
noncomputable section
namespace PeakFlat.CoverExponent
open MeasureTheory Measure Filter Metric Set Topology Module
open PeakFlat.ActualFourierLaw PeakFlat.ActualMoment PeakFlat.RadiusCover
  PeakFlat.ActualSpectrumUpperRate PeakFlat.NormalizedLowerSpectrum PeakFlat.CoverFourierPower
open scoped ENNReal NNReal
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [Nontrivial V]

def coverLog (ν : Measure V) (δ T : ℝ) :=
  Real.log (unitCoverCount (actualSpectrum ν δ T):ℝ)/Real.log T

def lowerCoverExponent (ν : Measure V) (δ : ℝ) := liminf (coverLog ν δ) atTop

def upperCoverExponent (ν : Measure V) (δ : ℝ) := limsup (coverLog ν δ) atTop

private theorem const_log_quotient (A : ℝ) :
    Tendsto (fun T : ℝ=>A/Real.log T) atTop (𝓝 0) := by
  simpa only [div_eq_mul_inv,mul_zero] using
    (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop).const_mul A

omit [FiniteDimensional ℝ V] [BorelSpace V] [Nontrivial V] in
private theorem spectrum_bounded (ν : Measure V) (δ T : ℝ) :
    Bornology.IsBounded (actualSpectrum ν δ T) :=
  (isBounded_closedBall : Bornology.IsBounded (closedBall (0:V) T)).subset inter_subset_left

theorem event_count_positive (ν : Measure V) [IsProbabilityMeasure ν] {δ : ℝ} (hδ : 0<δ) :
    ∀ᶠ T : ℝ in atTop,0<(unitCoverCount (actualSpectrum ν δ T):ℝ) := by
  obtain ⟨c,hc,hpos⟩ := spectrum_has_eventual_positive_volume ν hδ
  filter_upwards [hpos] with T hT
  have hI := realVolume_le_unitCover (spectrum_bounded ν δ T)
  exact pos_of_mul_pos_left ((hc.trans_le hT).trans_le hI) ENNReal.toReal_nonneg

private theorem log_tail_of_count_power (ν : Measure V) [IsProbabilityMeasure ν] {δ B p : ℝ}
    (hδ : 0<δ) (hB : 0≤B)
    (hPower : ∀ T≥1,(unitCoverCount (actualSpectrum ν δ T):ℝ)≤B*T^p)
    (q : ℝ) (hq : p<q) : ∀ᶠ T : ℝ in atTop,coverLog ν δ T≤q := by
  filter_upwards [eventually_ge_atTop (2:ℝ),event_count_positive ν hδ,
    (const_log_quotient (Real.log (B+1))).eventually_lt_const (sub_pos.mpr hq)] with T hT hN hErr
  have hT₁ : 1<T := one_lt_two.trans_le hT
  have hN' : (unitCoverCount (actualSpectrum ν δ T):ℝ)≤(B+1)*T^p :=
    (hPower T hT₁.le).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (Real.rpow_nonneg (by linarith only [hT]) _))
  have hLog := Real.log_le_log hN hN'
  rw [Real.log_mul (by positivity) (Real.rpow_pos_of_pos (zero_lt_one.trans hT₁) _).ne',
    Real.log_rpow (zero_lt_one.trans hT₁)] at hLog
  have hLogT := Real.log_pos hT₁
  calc
    _ ≤ (Real.log (B+1)+p*Real.log T)/Real.log T := div_le_div_of_nonneg_right hLog hLogT.le
    _ = p+Real.log (B+1)/Real.log T := by rw [add_div,mul_div_cancel_right₀ _ hLogT.ne',add_comm]
    _ ≤ q := by linarith only [hErr]

omit [FiniteDimensional ℝ V] [BorelSpace V] [Nontrivial V] in
private theorem cover_log_nonneg (ν : Measure V) (δ : ℝ) :
    ∀ᶠ T : ℝ in atTop,0≤coverLog ν δ T := by
  filter_upwards [eventually_ge_atTop (1:ℝ)] with T hT
  apply div_nonneg _ (Real.log_nonneg hT)
  let n := unitCoverCount (actualSpectrum ν δ T)
  change 0≤Real.log (n:ℝ)
  by_cases h : n=0
  · simp [h]
  · exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h)

theorem upper_cover_exponent_of_power_bound (ν : Measure V) [IsProbabilityMeasure ν] {δ B p : ℝ}
    (hδ : 0<δ) (hB : 0≤B)
    (hPower : ∀ T≥1,(unitCoverCount (actualSpectrum ν δ T):ℝ)≤B*T^p) :
    upperCoverExponent ν δ≤p := by
  have hlo := isCoboundedUnder_le_of_eventually_le atTop (cover_log_nonneg ν δ)
  have hup : IsBoundedUnder (·≤·) (atTop : Filter ℝ) (coverLog ν δ) :=
    ⟨p+1,eventually_map.mpr (log_tail_of_count_power ν hδ hB hPower _ (by linarith))⟩
  exact (limsup_le_iff' hlo hup).mpr (log_tail_of_count_power ν hδ hB hPower)

theorem upper_cover_exponent_from_collisions (ν : Measure V) [IsProbabilityMeasure ν] (m : ℕ)
    (L : ℝ≥0) (hL : LipschitzWith L (fourier ν)) (C ε : ℝ) (hC : 0≤C) {δ : ℝ} (hδ : 0<δ)
    (hSmall : ∀ r : ℝ,0<r → r≤1 →
      (PeakFlat.FourierCollision.differenceLaw (PeakFlat.ConvolutionEntropy.convolutionPower ν m)).real
        (closedBall (0:V) r)≤C*r^((finrank ℝ V:ℝ)-ε)) :
    upperCoverExponent ν δ≤ε+(2*(m:ℝ)+finrank ℝ V)*δ := by
  obtain ⟨A,hA,hm⟩ := fourier_even_moment_exponent_from_collision ν m C ε hC hSmall
  obtain ⟨B,hB,h⟩ := count_power_from_moment ν L hL m hA hδ hm
  exact upper_cover_exponent_of_power_bound ν hδ hB h

theorem cover_logs_upper (ν : Measure V) [IsProbabilityMeasure ν] {δ : ℝ} (hδ : 0<δ) :
    ∀ᶠ T : ℝ in atTop,coverLog ν δ T≤(finrank ℝ V:ℝ)+1 := by
  let d := finrank ℝ V
  let r : ℝ := 1/2
  let B := 2^d*volume.real (closedBall (0:V) 1)/(volume.real (ball (0:V) r))
  have hbr : 0<volume.real (ball (0:V) r) :=
    ENNReal.toReal_pos (measure_ball_pos volume (0:V) (by norm_num [r])).ne'
      ((measure_mono ball_subset_closedBall).trans_lt ((isCompact_closedBall (0:V) r).measure_lt_top)).ne
  have hPow (T : ℝ) (hT : 1≤T) : (unitCoverCount (actualSpectrum ν δ T):ℝ)≤B*T^(d:ℝ) := by
    let U := closedBall (0:V) (2*T)
    have hU : volume U≠⊤ := ((isCompact_closedBall (0:V) (2*T)).measure_lt_top).ne
    have hSub (x : V) (hx : x∈actualSpectrum ν δ T) : ball x r⊆U := by
      intro y hy
      have hxT := mem_closedBall_zero_iff.mp hx.1
      have hxy := mem_ball.mp hy
      have hD := dist_triangle y x 0
      rw [dist_zero_right,dist_zero_right] at hD
      exact mem_closedBall_zero_iff.mpr (by dsimp [r] at hxy; linarith)
    have H := (le_div_iff₀ hbr).mpr
      (unitCover_le_volume_of_thickening (spectrum_bounded ν δ T) hU le_rfl hSub)
    have hv : volume.real U=(2*T)^d*volume.real (closedBall (0:V) 1) := by
      unfold U
      rw [measureReal_def,addHaar_closedBall_eq_addHaar_ball,←measureReal_def,
        PeakFlat.ActualSpectrumPackingLower.volume_ball_real_scale _ (by linarith),
        measureReal_def,←addHaar_closedBall_eq_addHaar_ball,←measureReal_def]
    rw [hv] at H
    rw [Real.rpow_natCast]
    refine H.trans_eq ?_
    rw [mul_pow]
    unfold B
    ring
  exact log_tail_of_count_power ν hδ (by dsimp [B]; positivity) hPow _ (by linarith)

theorem lower_cover_le_upper (ν : Measure V) [IsProbabilityMeasure ν] {δ : ℝ} (hδ : 0<δ) :
    lowerCoverExponent ν δ≤upperCoverExponent ν δ :=
  liminf_le_limsup ⟨_,eventually_map.mpr (cover_logs_upper ν hδ)⟩
    ⟨0,eventually_map.mpr (cover_log_nonneg ν δ)⟩

theorem lower_volume_le_lower_cover (ν : Measure V) [IsProbabilityMeasure ν] {δ : ℝ} (hδ : 0<δ) :
    lowerExponent ν δ≤lowerCoverExponent ν δ := by
  let A := volume.real (closedBall (0:V) 1)
  obtain ⟨c,hc,hPos⟩ := spectrum_has_eventual_positive_volume ν hδ
  have hLog (ε : ℝ) (hε : 0<ε) :
      ∀ᶠ T : ℝ in atTop,spectrumLog ν δ T≤coverLog ν δ T+ε := by
    filter_upwards [eventually_ge_atTop (2:ℝ),hPos,event_count_positive ν hδ,
      (const_log_quotient (Real.log A)).eventually_lt_const hε] with T hT hV hN hErr
    have hI := realVolume_le_unitCover (spectrum_bounded ν δ T)
    have hv : 0<volume.real (actualSpectrum ν δ T) := hc.trans_le hV
    have hA : 0<A := (pos_of_mul_pos_right (hv.trans_le hI) hN.le)
    have hx := Real.log_le_log hv hI
    rw [Real.log_mul hN.ne' hA.ne'] at hx
    have ht := Real.log_pos (one_lt_two.trans_le hT)
    change Real.log (volume.real (actualSpectrum ν δ T))/Real.log T≤_
    calc
      _ ≤ (Real.log (unitCoverCount (actualSpectrum ν δ T):ℝ)+Real.log A)/Real.log T :=
        div_le_div_of_nonneg_right hx ht.le
      _ ≤ coverLog ν δ T+ε := by rw [add_div]; exact add_le_add_right hErr.le _
  apply (le_liminf_iff' (isCoboundedUnder_ge_of_eventually_le atTop (cover_logs_upper ν hδ))
    ⟨0,eventually_map.mpr (cover_log_nonneg ν δ)⟩).mpr
  intro q hq
  let ε := (lowerExponent ν δ-q)/2
  have hε : 0<ε := by dsimp [ε]; linarith
  have hl : ∀ᶠ T : ℝ in atTop,q+ε≤spectrumLog ν δ T :=
    (le_liminf_iff' (isCoboundedUnder_ge_of_eventually_le atTop (spectrum_log_upper_bound ν hδ))
      ⟨-1,eventually_map.mpr (spectrum_log_lower_bound ν hδ (by norm_num))⟩).mp le_rfl
      (q+ε) (by change q+ε<lowerExponent ν δ; dsimp [ε]; linarith)
  filter_upwards [hl,hLog ε hε] with T hl hu
  linarith

#print axioms lower_volume_le_lower_cover
#print axioms upper_cover_exponent_from_collisions
end PeakFlat.CoverExponent
