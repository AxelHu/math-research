import TrigonometricGaps.DualFinite
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.MeasureTheory.Measure.Support

/-!
# Duality with arbitrary probability measures

A half-interval certificate produces a translated symmetric probability. Conversely
every probability with the required Fourier zeros rules out a positive witness.
This uses the topological support, and the measure in the converse need not be
discrete or symmetric.
-/

noncomputable section

open Set MeasureTheory

namespace TrigonometricGaps.Dual

variable {ι : Type*}

/-- The additive character evaluated at a real frequency and a real position. -/
def wave (t x : ℝ) : ℂ :=
  Complex.exp (((-(2 * Real.pi * t * x) : ℝ) : ℂ) * Complex.I)

/-- Fourier coefficient with the negative sign and frequency measured in cycles. -/
def fourier (μ : Measure ℝ) (t : ℝ) : ℂ := ∫ x, wave t x ∂μ

/-- An actual probability on a translated closed interval, with all the prescribed zeros. -/
def SupportsDual (freq : ι → ℝ) (c L : ℝ) : Prop :=
  ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ μ.support ⊆ Icc (c - L / 2) (c + L / 2) ∧
    ∀ i, fourier μ (freq i) = 0

private theorem wave_add (t x y : ℝ) : wave t (x + y) = wave t x * wave t y := by
  unfold wave
  rw [mul_add, neg_add, Complex.ofReal_add, add_mul, Complex.exp_add]

private theorem wave_re (t x : ℝ) : (wave t x).re = Real.cos (2 * Real.pi * t * x) := by
  rw [wave, Complex.exp_ofReal_mul_I_re, Real.cos_neg]

private theorem wave_pair (t c x w : ℝ) :
    (w / 2) • (wave t (c + x) + wave t (c - x)) =
      wave t c * ((w * Real.cos (2 * Real.pi * t * x) : ℝ) : ℂ) := by
  have hpair : wave t x + wave t (-x) =
      ((2 * Real.cos (2 * Real.pi * t * x) : ℝ) : ℂ) := by
    apply Complex.ext
    · rw [Complex.add_re, wave_re, wave_re, mul_neg, Real.cos_neg, Complex.ofReal_re]
      ring
    · rw [Complex.add_im, wave, wave, Complex.exp_ofReal_mul_I_im,
        Complex.exp_ofReal_mul_I_im, mul_neg, neg_neg, Real.sin_neg, Complex.ofReal_im]
      ring
  rw [sub_eq_add_neg c x, wave_add, wave_add, ← mul_add, hpair, Complex.real_smul]
  push_cast
  ring

private def pair (c x w : ℝ) : Measure ℝ :=
  ENNReal.ofReal (w / 2) • (Measure.dirac (c + x) + Measure.dirac (c - x))

private theorem pair_mass (c x w : ℝ) (hw : 0 ≤ w) :
    pair c x w univ = ENNReal.ofReal w := by
  have hw' : 0 ≤ w / 2 := by positivity
  rw [pair, Measure.smul_apply, Measure.add_apply, measure_univ, measure_univ,
    smul_eq_mul, mul_add, mul_one, ← ENNReal.ofReal_add hw' hw', add_halves]

private theorem pair_integrable (c x w t : ℝ) : Integrable (wave t) (pair c x w) := by
  unfold pair
  apply Integrable.smul_measure _ ENNReal.ofReal_ne_top
  exact (integrable_dirac (by simp)).add_measure (integrable_dirac (by simp))

private theorem pair_transform (c x w t : ℝ) (hw : 0 ≤ w) :
    (∫ y, wave t y ∂pair c x w) =
      wave t c * ((w * Real.cos (2 * Real.pi * t * x) : ℝ) : ℂ) := by
  have hw' : 0 ≤ w / 2 := by positivity
  rw [pair, integral_smul_measure, ENNReal.toReal_ofReal hw',
    integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp)),
    integral_dirac, integral_dirac]
  exact wave_pair t c x w

private theorem pair_carried {x L : ℝ} (hx : x ∈ Icc 0 (L / 2)) (c w : ℝ) :
    ∀ᵐ y ∂pair c x w, y ∈ Icc (c - L / 2) (c + L / 2) := by
  unfold pair
  apply Measure.ae_smul_measure
  have hdirac (y : ℝ) := ae_dirac_iff (a := y)
    (p := fun z => z ∈ Icc (c - L / 2) (c + L / 2)) measurableSet_Icc
  rw [ae_add_measure_iff, hdirac, hdirac]
  exact ⟨⟨by linarith [hx.1, hx.2], by linarith [hx.2]⟩,
         ⟨by linarith [hx.2], by linarith [hx.1, hx.2]⟩⟩

/-- Each node of weight `w` gives equal masses `w/2` at its two translates. -/
theorem Certificate.supportsDual [Fintype ι] {freq : ι → ℝ} {L : ℝ}
    (h : Certificate freq L) (c : ℝ) : SupportsDual freq c L := by
  obtain ⟨x, w, hx, hw, hsum, hcos⟩ := h
  refine ⟨∑ j, pair c (x j) (w j), ?_, ?_, ?_⟩
  · constructor
    rw [Measure.finset_sum_apply]
    have heq (j) := pair_mass c (x j) (w j) (hw j)
    simp_rw [heq]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hw i), hsum, ENNReal.ofReal_one]
  · apply Measure.support_subset_of_isClosed isClosed_Icc
    exact ae_finsetSum_measure_iff.mpr (fun j _ => pair_carried (hx j) c (w j))
  · intro i
    unfold fourier
    rw [integral_finset_sum_measure (fun j _ => pair_integrable c (x j) (w j) (freq i))]
    have heq (j) := pair_transform c (x j) (w j) (freq i) (hw j)
    simp_rw [heq]
    rw [← Finset.mul_sum, ← Complex.ofReal_sum, hcos, Complex.ofReal_zero, mul_zero]

private theorem shifted_cos_zero {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {t : ℝ} (h : fourier μ t = 0) (c : ℝ) :
    (∫ x, Real.cos (2 * Real.pi * t * (x - c)) ∂μ) = 0 := by
  have hint : Integrable (fun x => wave t (x - c)) μ := by
    apply (integrable_const (1 : ℝ)).mono'
    · have hc : Continuous (fun x => wave t (x - c)) := by
        unfold wave
        fun_prop
      exact hc.aestronglyMeasurable
    · exact ae_of_all μ fun x => (Complex.norm_exp_ofReal_mul_I _).le
  have hzero : (∫ x, wave t (x - c) ∂μ) = 0 := by
    simp_rw [sub_eq_add_neg, wave_add]
    calc
      _ = fourier μ t * wave t (-c) := integral_mul_const (wave t (-c)) (wave t)
      _ = 0 := by rw [h, zero_mul]
  have hre := integral_re hint
  change (∫ x, (wave t (x - c)).re ∂μ) = (∫ x, wave t (x - c) ∂μ).re at hre
  simp_rw [wave_re, hzero, Complex.zero_re] at hre
  exact hre

/-- An arbitrary dual law, even a nonsymmetric one, excludes every strict witness. -/
theorem SupportsDual.not_positive [Fintype ι] {freq : ι → ℝ} {c L : ℝ}
    (h : SupportsDual freq c L) : ¬ Positive freq L := by
  obtain ⟨μ, hμ, hs, hz⟩ := h
  intro hp
  obtain ⟨a, ha⟩ := positive_iff_even.mp hp
  let f := fun i x => a i * Real.cos (2 * Real.pi * freq i * (x - c))
  have hint (i) : Integrable (f i) μ := by
    apply Integrable.const_mul
    apply (integrable_const (1 : ℝ)).mono'
    · apply Continuous.aestronglyMeasurable
      fun_prop
    · exact ae_of_all μ fun x => by
        rw [Real.norm_eq_abs]
        exact Real.abs_cos_le_one _
  have hzero : (∫ x, ∑ i, f i x ∂μ) = 0 := by
    rw [integral_finset_sum _ (fun i _ => hint i)]
    refine Finset.sum_eq_zero fun i _ => ?_
    unfold f
    rw [integral_const_mul, shifted_cos_zero (hz i) c, mul_zero]
  have hpos : ∀ᵐ x ∂μ, 0 < ∑ i, f i x := by
    have hs' : ∀ᵐ x ∂μ, x ∈ μ.support := Measure.support_mem_ae
    filter_upwards [hs'] with x hx
    have hxc := hs hx
    exact ha (x - c) ⟨by linarith [hxc.1], by linarith [hxc.2]⟩
  have heq := (integral_eq_zero_iff_of_nonneg_ae
    (hpos.mono (fun _ hx => hx.le)) (integrable_finset_sum _ (fun i _ => hint i))).mp hzero
  obtain ⟨x, hgt, he⟩ := (hpos.and heq).exists
  exact hgt.ne' he

variable [Fintype ι] {freq : ι → ℝ} {L : ℝ}

/-- Finite compression and its converse, independent of the centre of the interval. -/
theorem supportsDual_iff_certificate (c : ℝ) (hL : 0 ≤ L) :
    SupportsDual freq c L ↔ Certificate freq L :=
  ⟨fun h => (not_positive_iff_certificate hL).mp h.not_positive,
    fun h => h.supportsDual c⟩

private theorem translate_trig (freq a b : ι → ℝ) (c : ℝ) :
    ∃ u v, ∀ x, trig freq u v x = trig freq a b (x + c) := by
  let θ := fun i => 2 * Real.pi * freq i * c
  refine ⟨fun i => a i * Real.cos (θ i) + b i * Real.sin (θ i),
          fun i => b i * Real.cos (θ i) - a i * Real.sin (θ i), ?_⟩
  intro x
  unfold trig
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_add (2 * Real.pi * freq i) x c, Real.cos_add, Real.sin_add]
  unfold θ
  ring

/-- The frequency set is unchanged by translating the positive interval. -/
theorem positive_on_iff (c : ℝ) :
    (∃ a b, ∀ x ∈ Icc (c - L / 2) (c + L / 2), 0 < trig freq a b x) ↔ Positive freq L := by
  constructor
  · rintro ⟨a, b, h⟩
    obtain ⟨u, v, heq⟩ := translate_trig freq a b c
    refine ⟨u, v, fun x hx => ?_⟩
    rw [heq]
    exact h _ ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · rintro ⟨a, b, h⟩
    obtain ⟨u, v, heq⟩ := translate_trig freq a b (-c)
    refine ⟨u, v, fun x hx => ?_⟩
    rw [heq]
    exact h _ ⟨by linarith [hx.1], by linarith [hx.2]⟩

/-- The alternative on the same closed interval, at any centre. -/
theorem not_positive_on_iff_supportsDual (c : ℝ) (hL : 0 ≤ L) :
    (¬ ∃ a b, ∀ x ∈ Icc (c - L / 2) (c + L / 2), 0 < trig freq a b x) ↔
      SupportsDual freq c L := by
  rw [positive_on_iff, not_positive_iff_certificate hL, supportsDual_iff_certificate c hL]

/-- Every centre admits a dual probability exactly from the critical length on. -/
theorem supportsDual_iff_M_le [Nonempty ι] (hf : ∀ i, 0 < freq i)
    (c : ℝ) (hL : 0 ≤ L) : SupportsDual freq c L ↔ M freq ≤ L :=
  (supportsDual_iff_certificate c hL).trans (certificate_iff_M_le hf hL)

/-- Lemma 2.1, allowing any translate and an arbitrary probability measure. -/
theorem isLeast_probability_lengths [Nonempty ι] (hf : ∀ i, 0 < freq i) :
    IsLeast {L : ℝ | 0 ≤ L ∧ ∃ c, SupportsDual freq c L} (M freq) := by
  constructor
  · exact ⟨(M_pos hf).le, 0, (isLeast_dualLengths hf).1.2.supportsDual 0⟩
  · rintro K ⟨hK, c, hc⟩
    exact (supportsDual_iff_M_le hf c hK).mp hc

end TrigonometricGaps.Dual
