import DependentRotations.WeakCover
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Recovering a value from a mean square and a one-point modulus
-/

noncomputable section
namespace DependentRotations.Mixing
open MeasureTheory

variable {G E : Type*} [MeasurableSpace G] {μ : Measure G} [IsProbabilityMeasure μ]
  [NormedAddCommGroup E]

/-- The test is only compared with its specified value on the good set. -/
theorem square_to_value {A : Set G} (hA : MeasurableSet A)
    {C B L : ℝ} (hc : 0 ≤ C) (hB : 0 ≤ B) (hm : 1 ≤ C * μ.real A)
    {f : G → E} (hf : Integrable (fun g => ‖f g‖^2) μ)
    (hu : ∫ g, ‖f g‖^2 ∂μ ≤ B^2)
    {x : E} (hx : ∀ g ∈ A, ‖x - f g‖ ≤ L) :
    ‖x‖ ≤ L + Real.sqrt C * B := by
  rcases le_total ‖x‖ L with h|h
  · exact h.trans (le_add_of_nonneg_right (by positivity))
  have hi : μ.real A * (‖x‖ - L)^2 ≤ ∫ g, ‖f g‖^2 ∂μ := by
    have ht : ∫ _g in A, (‖x‖ - L)^2 ∂μ ≤ ∫ g in A, ‖f g‖^2 ∂μ := by
      refine setIntegral_mono_on (integrableOn_const) hf.integrableOn hA ?_
      intro g hg
      refine pow_le_pow_left₀ (sub_nonneg.mpr h) ?_ 2
      linarith only [(norm_sub_norm_le x (f g)).trans (hx g hg)]
    rw [setIntegral_const, smul_eq_mul] at ht
    exact ht.trans (setIntegral_le_integral hf (Filter.Eventually.of_forall fun g => sq_nonneg _))
  have hsq : (‖x‖ - L)^2 ≤ (Real.sqrt C * B)^2 := by
    rw [mul_pow, Real.sq_sqrt hc]
    calc
      _ ≤ C * μ.real A * (‖x‖ - L)^2 :=
        le_mul_of_one_le_left (sq_nonneg _) hm
      _ ≤ C * B^2 := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (hi.trans hu) hc
  linarith only [le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg C) hB)]

variable {J : Type*} [Fintype J] [Group G] [MeasurableMul G] [μ.IsMulLeftInvariant]
  {d : G → G → ℝ} {F : G → J → ℝ} {C : ℝ}

/-- Only left translation invariance is required, at the identity. -/
theorem ball_translate (μ : Measure G) [μ.IsMulLeftInvariant]
    (hd : ∀ g h, d g (g*h) = d 1 h) (r : ℝ) (g : G) :
    μ.real (closedBall d g r) = μ.real (closedBall d 1 r) := by
  have h : (fun h => g*h) ⁻¹' closedBall d g r = closedBall d 1 r := by
    ext h
    change d g (g*h) ≤ r ↔ d 1 h ≤ r
    rw [hd]
  unfold Measure.real
  rw [← measure_preimage_mul μ g (closedBall d g r), h]

theorem BoxChart.value_bound (h : BoxChart d F C)
    (hd : ∀ g h, d g (g*h) = d 1 h)
    {s L B : ℝ} (hs : 1 ≤ s) (hL : 0 ≤ L) (hB : 0 ≤ B)
    (hm : MeasurableSet (closedBall d 1 (1/s)))
    {f : G → E} (hf : Integrable (fun g => ‖f g‖^2) μ)
    (hu : ∫ g, ‖f g‖^2 ∂μ ≤ B^2)
    (hl : ∀ g, ‖f 1 - f g‖ ≤ d 1 g * L) :
    ‖f 1‖ ≤ L/s + Real.sqrt (((2*C+3)*s)^Fintype.card J) * B := by
  have hc := h.nonneg
  have hs' := zero_lt_one.trans_le hs
  refine square_to_value hm (by positivity) hB
    (h.ball_mass hs 1 (fun g => (ball_translate μ hd _ g).le)) hf hu ?_
  intro g hg
  refine (hl g).trans ((mul_le_mul_of_nonneg_right (show d 1 g ≤ 1/s from hg) hL).trans_eq ?_)
  ring

end DependentRotations.Mixing
