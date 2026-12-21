import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod

/-!
The Laplace representation used to move Fourier zeros.  The change of
variable to the logistic coordinate lets us use Euler's beta integral
directly.  All exponential moments are taken strictly inside the arc.
-/

noncomputable section
open MeasureTheory Set Real
open scoped ENNReal

namespace TrigonometricGaps.Exchange

private theorem beta_half {a : ℝ} (ha : 0 < a) (h : a < 1) :
    (∫ t in Ioo (0 : ℝ) 1, t ^ (a - 1) * (1 - t) ^ (-a)) =
      π / sin (π * a) := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  have he : (∫ t in Ioo (0 : ℝ) 1, ((t ^ (a - 1) * (1 - t) ^ (-a) : ℝ) : ℂ)) =
      Complex.betaIntegral a (1 - a) := by
    rw [Complex.betaIntegral, intervalIntegral.integral_of_le (by norm_num),
      integral_Ioc_eq_integral_Ioo]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro t ht
    dsimp only
    rw [Complex.ofReal_mul, Complex.ofReal_cpow ht.1.le,
      Complex.ofReal_cpow (sub_nonneg.mpr ht.2.le)]
    push_cast
    rw [show 1 - (a : ℂ) - 1 = -a by ring]
  have h₁ : 0 < (a : ℂ).re := ha
  have h₂ : 0 < (1 - (a : ℂ)).re := by simpa using sub_pos.mpr h
  rw [he, Complex.betaIntegral_eq_Gamma_mul_div _ _ h₁ h₂,
    Complex.Gamma_mul_Gamma_one_sub, add_sub_cancel, Complex.Gamma_one, div_one]
  push_cast
  rfl

private def logit (t : ℝ) : ℝ := (log t - log (1 - t)) / (2 * π)

private def weight (t : ℝ) : ℝ := exp (-(log t + log (1 - t)) / 2) / π

private def secMeasure : Measure ℝ :=
  ((volume.restrict (Ioo (0 : ℝ) 1)).withDensity fun t => ENNReal.ofReal (weight t)).map logit

private theorem secant {y : ℝ} (hy : y ∈ Ioo (-π) π) :
    (∫ u, exp (u * y) ∂secMeasure) = (cos (y / 2))⁻¹ := by
  have hl : Measurable logit := by unfold logit; fun_prop
  have hw : Measurable (fun t => ENNReal.ofReal (weight t)) := by unfold weight; fun_prop
  unfold secMeasure
  rw [integral_map hl.aemeasurable (by fun_prop),
    integral_withDensity_eq_integral_toReal_smul hw (by exact ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  let a := y / (2 * π) + 1 / 2
  have ha : 0 < a := by
    dsimp [a]
    apply neg_lt_iff_pos_add.mp
    rw [lt_div_iff₀ (by positivity)]
    linarith [hy.1]
  have ha' : a < 1 := by
    dsimp [a]
    rw [← lt_sub_iff_add_lt, div_lt_iff₀ (by positivity)]
    linarith [hy.2]
  have hy' : π * a = y / 2 + π / 2 := by
    dsimp [a]
    field_simp
  calc
    _ = ∫ t in Ioo (0 : ℝ) 1, (t ^ (a - 1) * (1 - t) ^ (-a)) / π := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro t ht
      dsimp only
      rw [ENNReal.toReal_ofReal (by unfold weight; positivity), smul_eq_mul,
        rpow_def_of_pos ht.1, rpow_def_of_pos (sub_pos.mpr ht.2)]
      unfold weight logit
      rw [div_mul_eq_mul_div, ← exp_add, ← exp_add]
      dsimp [a]
      congr 2
      ring
    _ = (cos (y / 2))⁻¹ := by
      rw [integral_div, beta_half ha ha', hy', sin_add_pi_div_two]
      have hc := cos_pos_of_mem_Ioo (x := y / 2) ⟨by linarith [hy.1], by linarith [hy.2]⟩
      field_simp

/-- Positive Laplace representation with finite moments on the open arc. -/
def Laplace (b : ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ ∀ x ∈ Ioo (-b) b,
    (∫ u, exp (u * x) ∂μ) = f x ∧ 0 < f x

variable {b : ℝ} {f g : ℝ → ℝ}

theorem Laplace.of_eq (hb : 0 < b) (μ : Measure ℝ)
    (h : ∀ x ∈ Ioo (-b) b, (∫ u, exp (u * x) ∂μ) = f x ∧ 0 < f x) :
    Laplace b f := by
  obtain ⟨he, hp⟩ := h 0 ⟨by linarith, hb⟩
  have hi := Integrable.of_integral_ne_zero (he.trans_ne hp.ne')
  have hi' : Integrable (fun _ => (1 : ℝ)) μ := by simpa using hi
  exact ⟨μ, (integrable_const_iff_isFiniteMeasure one_ne_zero).mp hi', h⟩

theorem Laplace.mul (hf : Laplace b f) (hg : Laplace b g) :
    Laplace b (fun x => f x * g x) := by
  obtain ⟨μ, hμ, h₁⟩ := hf
  obtain ⟨ν, hν, h₂⟩ := hg
  refine ⟨(μ.prod ν).map (fun p => p.1 + p.2), inferInstance, ?_⟩
  intro x hx
  refine ⟨?_, mul_pos (h₁ x hx).2 (h₂ x hx).2⟩
  dsimp only
  rw [integral_map (by fun_prop) (by fun_prop), ← (h₁ x hx).1, ← (h₂ x hx).1,
    ← integral_prod_mul]
  simp_rw [add_mul, exp_add]

private theorem secant_shift (hb : 0 < b) (c : ℝ) (hc : |c| + b ≤ π) :
    Laplace b (fun x => (cos ((x + c) / 2))⁻¹) := by
  apply Laplace.of_eq hb (secMeasure.withDensity fun u => ENNReal.ofReal (exp (u * c)))
  intro x hx
  have hm : x + c ∈ Ioo (-π) π :=
    ⟨by linarith [hx.1, neg_le_abs c], by linarith [hx.2, le_abs_self c]⟩
  refine ⟨?_, inv_pos.mpr (cos_pos_of_mem_Ioo ⟨by linarith [hm.1], by linarith [hm.2]⟩)⟩
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), ← secant hm]
  apply integral_congr_ae
  filter_upwards with u
  rw [ENNReal.toReal_ofReal (exp_pos _).le, smul_eq_mul, ← exp_add, mul_add, add_comm]

theorem invCosAdd (hb : 0 < b) {c : ℝ} (hc : |c| + b ≤ π) :
    Laplace b (fun x => (cos x + cos c)⁻¹) := by
  have hhalf : Laplace b (fun _ => 2⁻¹) := by
    apply Laplace.of_eq hb ((2 : ℝ≥0∞)⁻¹ • Measure.dirac 0)
    intro x _
    simp [integral_smul_measure]
  have h := (hhalf.mul (secant_shift hb c hc)).mul
    (secant_shift hb (-c) (by simpa using hc))
  simpa only [cos_add_cos, mul_inv, ← sub_eq_add_neg] using h

theorem reciprocal (hb : 0 < b) {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (hc : ∀ i ∈ s, |c i| + b ≤ π) :
    Laplace b (fun x => (∏ i ∈ s, (cos x + cos (c i)))⁻¹) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    apply Laplace.of_eq hb (Measure.dirac 0)
    simp
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi, mul_inv]
    exact (invCosAdd hb (hc i (Finset.mem_insert_self i s))).mul
      (ih fun j hj => hc j (Finset.mem_insert_of_mem hj))

end TrigonometricGaps.Exchange
