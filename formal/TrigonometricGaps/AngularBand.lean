import TrigonometricGaps.Grid
import TrigonometricGaps.DualMeasure

/-!
# From a band on an angular interval to the length in turns

Annihilation is proved for arbitrary probability measures on the real line.
The angular convention is positive in the exponent, while the Fourier
transform of the measure has a negative sign.
-/

noncomputable section

open MeasureTheory Set Real
open scoped ComplexConjugate

namespace TrigonometricGaps.Angular

/-- Angular displacement from the centre, in radians. -/
def radians (c x : ℝ) : ℝ := 2 * π * (x - c)

theorem radians_mem {b c x : ℝ} (hx : x ∈ Icc (c - b / π / 2) (c + b / π / 2)) :
    radians c x ∈ Icc (-b) b := by
  have h : 2 * π * (b / π / 2) = b := by field_simp
  have hp : 0 < 2 * π := by positivity
  unfold radians
  constructor
  · rw [← h, ← mul_neg]
    apply mul_le_mul_of_nonneg_left _ hp.le
    linarith [hx.1]
  · rw [← h]
    apply mul_le_mul_of_nonneg_left _ hp.le
    linarith [hx.2]

private theorem wave_radians (t c x : ℝ) :
    Exchange.wave t (radians c x) = Dual.wave t c * conj (Dual.wave t x) := by
  unfold Exchange.wave Exchange.pole radians Dual.wave
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

private theorem fourier_neg (μ : Measure ℝ) (t : ℝ) :
    Dual.fourier μ (-t) = conj (Dual.fourier μ t) := by
  have heq (x : ℝ) : Dual.wave (-t) x = conj (Dual.wave t x) := by
    unfold Dual.wave
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring
  unfold Dual.fourier
  simp_rw [heq]
  exact integral_conj

/-- This identity preserves the order of the grid nodes after a change of units. -/
theorem integral_wave_eq (μ : Measure ℝ) (t c : ℝ) :
    (∫ x, Exchange.wave t (radians c x) ∂μ) = Dual.wave t c * conj (Dual.fourier μ t) := by
  simp_rw [wave_radians]
  calc
    _ = Dual.wave t c * ∫ x, conj (Dual.wave t x) ∂μ :=
      integral_const_mul (Dual.wave t c) (fun x => conj (Dual.wave t x))
    _ = _ := congrArg (Dual.wave t c * ·) integral_conj

theorem integral_wave_zero_iff (μ : Measure ℝ) (t c : ℝ) :
    (∫ x, Exchange.wave t (radians c x) ∂μ) = 0 ↔ Dual.fourier μ t = 0 := by
  rw [integral_wave_eq]
  have hn : Dual.wave t c ≠ 0 := Complex.exp_ne_zero _
  simp [hn]

private theorem wave_integrable (μ : Measure ℝ) [IsProbabilityMeasure μ] (t c : ℝ) :
    Integrable (fun x => Exchange.wave t (radians c x)) μ := by
  apply (integrable_const (1 : ℝ)).mono'
  · apply Continuous.aestronglyMeasurable
    exact (continuous_iff_continuousAt.mpr fun x => (Exchange.wave_deriv t x).continuousAt).comp
      (show Continuous (radians c) by
        unfold radians
        fun_prop)
  · apply ae_of_all
    intro x
    rw [wave_radians, norm_mul, RCLike.norm_conj]
    have hnorm (y : ℝ) : ‖Dual.wave t y‖ = 1 := Complex.norm_exp_ofReal_mul_I _
    rw [hnorm, hnorm, one_mul]

/-- A finite complex band has zero mean when the positive frequencies vanish. -/
theorem band_integral {A : Set ℝ} {Q : ℝ → ℂ} (hQ : Exchange.Band A Q)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hz : ∀ t ∈ A, Dual.fourier μ t = 0)
    (c : ℝ) :
    Integrable (fun x => Q (radians c x)) μ ∧ (∫ x, Q (radians c x) ∂μ) = 0 := by
  induction hQ with
  | zero => exact ⟨integrable_zero _ _ _, integral_zero _ _⟩
  | term t a ht =>
    have hf := hz _ ht
    have hzero : Dual.fourier μ t = 0 := by
      rcases le_total 0 t with h | h
      · rwa [abs_of_nonneg h] at hf
      · rw [abs_of_nonpos h, fourier_neg] at hf
        simpa using hf
    refine ⟨(wave_integrable μ t c).const_mul a, ?_⟩
    calc
      _ = a * ∫ x, Exchange.wave t (radians c x) ∂μ :=
        integral_const_mul a (fun x => Exchange.wave t (radians c x))
      _ = 0 := by rw [(integral_wave_zero_iff μ t c).mpr hzero, mul_zero]
  | add _ _ hf hg =>
    refine ⟨hf.1.add hg.1, ?_⟩
    rw [integral_add hf.1 hg.1, hf.2, hg.2, zero_add]

/-- Nonnegativity on the whole closed arc forces almost every point of any
dual law on that arc into the zero set of the real part. -/
theorem band_contact {A : Set ℝ} {Q : ℝ → ℂ} {b c : ℝ}
    (hQ : Exchange.Band A Q) (hn : ∀ x ∈ Icc (-b) b, 0 ≤ (Q x).re)
    {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hs : μ.support ⊆ Icc (c - b / π / 2) (c + b / π / 2))
    (hz : ∀ t ∈ A, Dual.fourier μ t = 0) :
    ∀ᵐ x ∂μ, (Q (radians c x)).re = 0 := by
  obtain ⟨hi, hi0⟩ := band_integral hQ hz c
  have hnonneg : ∀ᵐ x ∂μ, 0 ≤ (Q (radians c x)).re := by
    have hsup : ∀ᵐ x ∂μ, x ∈ μ.support := Measure.support_mem_ae
    exact hsup.mono fun x hx => hn _ (radians_mem (hs hx))
  have hre := integral_re hi
  change (∫ x, (Q (radians c x)).re ∂μ) = (∫ x, Q (radians c x) ∂μ).re at hre
  rw [hi0, Complex.zero_re] at hre
  exact (integral_eq_zero_iff_of_nonneg_ae hnonneg hi.re).mp hre

/-- A strictly positive real part gives a strict improvement in interval length. -/
theorem lt_M_of_strict_band {ι : Type*} [Fintype ι] [Nonempty ι]
    {freq : ι → ℝ} (hf : ∀ i, 0 < freq i) {b : ℝ} (hb : 0 < b)
    {Q : ℝ → ℂ} (hQ : Exchange.Band (range freq) Q)
    (hp : ∀ x ∈ Icc (-b) b, 0 < (Q x).re) : b / π < Dual.M freq := by
  by_contra! h
  obtain ⟨μ, hμ, hs, hz⟩ := (Dual.supportsDual_iff_M_le hf 0
    (div_nonneg hb.le pi_pos.le)).mpr h
  have hz' : ∀ t ∈ range freq, Dual.fourier μ t = 0 := by
    rintro _ ⟨i, rfl⟩
    exact hz i
  have hzero := band_contact hQ (fun x hx => (hp x hx).le) hs hz'
  have hsup : ∀ᵐ x ∂μ, x ∈ μ.support := Measure.support_mem_ae
  obtain ⟨x, hx, he⟩ := (hsup.and hzero).exists
  exact (hp _ (radians_mem (hs hx))).ne' he

end TrigonometricGaps.Angular
