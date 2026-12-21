import LocalPollard.DriftBase

/-! If the extra phase interval cannot interact with any active input,
only pairs of full periods contribute to the cost. -/

open MeasureTheory Set
noncomputable section
open TerminalDensity TerminalDensity.LocalAdd
namespace LocalPollard.Drift

open Arc
variable {P T : ℝ → ℝ} {p a t u k e : ℝ} {n : ℕ}

/-- Lift an arbitrary active phase to the actual interval `(0,p]`. The entire
extra interval then lands strictly beyond one copy of the test and before the next. -/
theorem empty_corner (ha : a ∈ Icc (0 : ℝ) 1) (hl : t ≤ u)
    (hr : u+e+p ≤ t-a+1) :
    ∀ y ∈ Ioc u (u+e), ∀ x : ℝ, arc p p x * arc a t (x+y) = 0 := by
  intro y hy x
  by_cases hx : Int.fract (p-x) < p
  · let z := p - Int.fract (p-x)
    have hz : 0 < z := sub_pos.mpr hx
    have hzp : z ≤ p := sub_le_self _ (Int.fract_nonneg _)
    have he : z = x + (⌊p-x⌋ : ℝ) := by
      unfold z Int.fract
      ring
    have hf : arc a t (z+y) = arc a t (x+y) := by
      rw [he, add_right_comm]
      simpa only [mul_one] using (arc_periodic a t).int_mul ⌊p-x⌋ (x+y)
    have h₀ : t < z+y := by linarith only [hl,hy.1,hz]
    have h₁ : z+y ≤ t-a+1 := by linarith only [hr,hy.2,hzp]
    have hfrac : Int.fract (t-(z+y)) = t-(z+y)+1 := by
      rw [← Int.fract_add_one, Int.fract_eq_self.mpr
        ⟨by linarith only [h₁,ha.1], by linarith only [h₀]⟩]
    rw [← hf]
    unfold arc
    rw [hfrac, if_neg (by linarith only [h₁] : ¬t-(z+y)+1 < a), mul_zero]
  · rw [arc, if_neg hx, zero_mul]

private theorem null_integral {f : ℝ → ℝ} (he : 0 ≤ e)
    (hz : ∀ y ∈ Ioc u (u+e), f y = 0) :
    (∫ y in u..u+e, f y) = 0 := by
  calc
    _ = ∫ _y in u..u+e, (0 : ℝ) := by
      apply intervalIntegral.integral_congr_ae
      rw [uIoc_of_le (le_add_of_nonneg_right he)]
      exact ae_of_all _ hz
    _ = 0 := by simp

private theorem input_integral (P : ℝ → ℝ) (k u : ℝ) (f : ℝ → ℝ) :
    (∫ x, input P k u x * f x) = ∫ x in (0 : ℝ)..1, P (u+k*x) * f x := by
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_indicator measurableSet_Ioc]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  by_cases hx : x ∈ Ioc (0 : ℝ) 1 <;> simp [input, Set.indicator, hx]

private theorem row_scale (hp : Profile P) (ht : Profile T)
    (fp : Function.Periodic P 1) (ft : Function.Periodic T 1)
    (hk : k = n + e) (he : 0 ≤ e)
    (hz : ∀ y ∈ Ioc u (u+e), ∀ x : ℝ, P x * T (x+y) = 0) (x : ℝ) :
    k * (∫ y, input P k u y * output T k u (x+y)) =
      n * (∫ z in (0 : ℝ)..1, P z * T (u+k*x+z)) ∨ P (u+k*x) = 0 := by
  by_cases h : P (u+k*x) = 0
  · exact Or.inr h
  left
  let f := fun z => P z * T (u+k*x+z)
  have hg : Profile f :=
    ⟨hp.meas.mul (ht.meas.comp (measurable_const.add measurable_id)),
      fun z => mul_nonneg (hp.nn z) (ht.nn _),
      fun z => (mul_le_of_le_one_right (hp.nn z) (ht.top _)).trans (hp.top z)⟩
  have fg : Function.Periodic f 1 := by
    intro z
    unfold f
    rw [fp z, ← add_assoc, ft _]
  have hn : (∫ z in u..u+e, f z) = 0 := by
    refine null_integral he fun z hzi => ?_
    have hr := (mul_eq_zero.mp (hz z hzi (u+k*x))).resolve_left h
    exact mul_eq_zero_of_right _ hr
  have hphase (y : ℝ) : output T k u (x+y) = T (u+k*x+(u+k*y)) := by
    unfold output
    rw [show 2*u+k*(x+y) = u+k*x+(u+k*y) by ring]
  rw [input_integral P k u]
  simp_rw [hphase]
  exact (partial_period hg fg hk u).trans (by rw [hn,add_zero])

theorem cost_scale (hp : Profile P) (ht : Profile T)
    (fp : Function.Periodic P 1) (ft : Function.Periodic T 1)
    (hk : k = n + e) (he : 0 ≤ e)
    (hz : ∀ y ∈ Ioc u (u+e), ∀ x : ℝ, P x * T (x+y) = 0) :
    k^2 * triple (input P k u) (input P k u) (output T k u) =
      (n : ℝ)^2 * (∫ x in (0 : ℝ)..1, row P P T x) := by
  have hn : (∫ z in u..u+e, row P P T z) = 0 := by
    refine null_integral he fun z hzi => ?_
    unfold row
    have hz' (x : ℝ) : P z * P x * T (z+x) = 0 := by
      rw [mul_assoc, add_comm z, hz z hzi, mul_zero]
    simp only [hz', intervalIntegral.integral_zero]
  have hrow := partial_period (row_profile hp hp ht) (row_periodic fp P ft) hk u
  rw [hn,add_zero] at hrow
  have hcost : k * triple (input P k u) (input P k u) (output T k u) =
      n * (∫ x in (0 : ℝ)..1, row P P T (u+k*x)) := by
    unfold triple
    simp_rw [mul_assoc, integral_const_mul]
    rw [input_integral P k u, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x _
    change k * (P (u+k*x) * (∫ y, input P k u y * output T k u (x+y))) =
      n * row P P T (u+k*x)
    unfold row
    simp_rw [mul_assoc, intervalIntegral.integral_const_mul]
    rw [mul_left_comm k, mul_left_comm (n : ℝ)]
    rcases row_scale hp ht fp ft hk he hz x with h | h
    · rw [h]
    · rw [h, zero_mul, zero_mul]
  rw [pow_two, mul_assoc, hcost, mul_left_comm k, hrow, pow_two, mul_assoc]

end LocalPollard.Drift
