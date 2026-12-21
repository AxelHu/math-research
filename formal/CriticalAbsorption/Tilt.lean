import CriticalAbsorption.Step

/-!
# Finding a tilt with zero sine coefficient

All integrals are for the original probability law, before the
displacements are cut off or a mark is discarded.
-/

namespace CriticalAbsorption.Step

open MeasureTheory Real Set Filter

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable (S : Step μ)

theorem sine_center : |S.sine 0| ≤ 2 * S.third + S.loss := by
  have h0 := S.sine_int (t := 0) (by norm_num)
  have h := integral_mono (h0.sub S.step_int).norm
    ((S.third_int.const_mul 2).add S.loss_int)
    (fun ω ↦ by simpa only [Pi.sub_apply, Pi.add_apply, Real.norm_eq_abs] using
      sinePart_error (S.mark ω) (S.X ω))
  have hh := (norm_integral_le_integral_norm _).trans h
  simp only [Pi.add_apply, Pi.sub_apply] at hh
  rw [Real.norm_eq_abs, integral_sub h0 S.step_int, S.center, sub_zero,
    integral_add (S.third_int.const_mul 2) S.loss_int, integral_const_mul] at hh
  exact hh

theorem sine_brackets {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1/4) :
    a / 4 * (S.second - S.third - S.loss) ≤ S.sine a - S.sine 0 ∧
    a / 4 * (S.second - S.third - S.loss) ≤ S.sine 0 - S.sine (-a) := by
  have hi := ((S.sq.sub S.third_int).sub S.loss_int).const_mul (a / 4)
  have h0 := S.sine_int (t := 0) (by norm_num)
  have hp := S.sine_int (t := a) (by rwa [abs_of_nonneg ha])
  have hm := S.sine_int (t := -a) (by rwa [abs_neg, abs_of_nonneg ha])
  have hh := integral_mono hi (hp.sub h0)
    (fun w ↦ sinePart_increase (S.mark w) ha ha' _)
  have hl := integral_mono hi (h0.sub hm)
    (fun w ↦ sinePart_decrease (S.mark w) ha ha' _)
  simp only [Pi.sub_apply] at hh hl
  erw [integral_const_mul, integral_sub (S.sq.sub S.third_int) S.loss_int,
    integral_sub S.sq S.third_int, integral_sub hp h0] at hh
  erw [integral_const_mul, integral_sub (S.sq.sub S.third_int) S.loss_int,
    integral_sub S.sq S.third_int, integral_sub h0 hm] at hl
  exact ⟨hh, hl⟩

theorem cosine_bound {t : ℝ} (ht : |t| ≤ 1/4) :
    1 - S.second / 2 + S.fourth / 128 - S.loss -
      |t| * (2 * S.third + 4 * S.loss) - t^2 * S.second ≤ S.cosine t := by
  have h1 := (integrable_const (μ := μ) (1 : ℝ)).sub (S.sq.div_const 2)
  have h2 := h1.add (S.fourth_int.div_const 128)
  have h3 := h2.sub S.loss_int
  have h4 := h3.add (S.step_int.const_mul t)
  have h5 := ((S.third_int.const_mul 2).add (S.loss_int.const_mul 4)).const_mul |t|
  have hh := integral_mono ((h4.sub h5).sub (S.sq.const_mul (t^2))) (S.cosine_int ht)
    (fun ω ↦ cosinePart_lower (S.mark ω) ht _)
  simp only [Pi.sub_apply, Pi.add_apply] at hh
  erw [integral_sub (h4.sub h5) (S.sq.const_mul _), integral_sub h4 h5,
    integral_add h3 (S.step_int.const_mul t), integral_sub h2 S.loss_int,
    integral_add h1 (S.fourth_int.div_const _), integral_sub (integrable_const _) (S.sq.div_const _),
    integral_const, integral_div, integral_div, integral_const_mul, S.center, mul_zero,
    add_zero, integral_const_mul, integral_add (S.third_int.const_mul 2) (S.loss_int.const_mul 4),
    integral_const_mul, integral_const_mul, integral_const_mul] at hh
  simpa only [probReal_univ, one_smul] using hh

theorem zero_sine {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1/4)
    (h : 2 * S.third + S.loss ≤ a / 4 * (S.second - S.third - S.loss)) :
    ∃ t, |t| ≤ a ∧ S.sine t = 0 := by
  obtain ⟨hh, hl⟩ := S.sine_brackets ha ha'
  obtain ⟨h₁, h₂⟩ := abs_le.mp S.sine_center
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc (neg_le_self ha) (S.sine_continuous ha')
    (show (0 : ℝ) ∈ Icc (S.sine (-a)) (S.sine a) from ⟨by linarith, by linarith⟩)
  exact ⟨t, abs_le.mpr ht, he⟩

theorem finite_tilt (hp : 0 < S.second) (hs : 64 * (S.third + S.loss) ≤ S.second) :
    ∃ t, |t| ≤ 16 * (S.third + S.loss) / S.second ∧ S.sine t = 0 ∧
      1 - S.second / 2 + S.fourth / 128 - S.loss -
        320 * (S.third + S.loss)^2 / S.second ≤ S.cosine t := by
  let a := 16 * (S.third + S.loss) / S.second
  have hB := S.third_nonneg
  have hL := S.loss_nonneg
  have ha : 0 ≤ a := by unfold a; positivity
  have ha' : a ≤ 1/4 := (div_le_iff₀ hp).mpr (by linarith)
  have he : a * S.second = 16 * (S.third + S.loss) := div_mul_cancel₀ _ hp.ne'
  have hb : 2 * S.third + S.loss ≤ a / 4 * (S.second - S.third - S.loss) := by
    nlinarith [mul_le_mul_of_nonneg_right ha' (add_nonneg hB hL)]
  obtain ⟨t, ht, h0⟩ := S.zero_sine ha ha' hb
  refine ⟨t, ht, h0, le_trans ?_ (S.cosine_bound (ht.trans ha'))⟩
  have he' : 320 * (S.third + S.loss)^2 / S.second = 20 * a * (S.third + S.loss) := by
    unfold a
    ring
  have hsq : t^2 ≤ a^2 := by simpa using pow_le_pow_left₀ (abs_nonneg _) ht 2
  rw [he']
  nlinarith [mul_le_mul_of_nonneg_right ht (show 0 ≤ 2 * S.third + 4 * S.loss by positivity),
    mul_le_mul_of_nonneg_right hsq hp.le, congrArg (fun b ↦ a*b) he]

end CriticalAbsorption.Step
