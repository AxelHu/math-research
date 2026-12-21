import CircleLists.Integral.Form

/-! An integrated Gram lower bound by completing the square. -/
noncomputable section
open MeasureTheory Finset
open scoped ComplexConjugate
namespace CircleLists.Integral

variable {I Z : Type*} [Fintype I] [MeasurableSpace Z]
  {μ : Measure Z} {F : I → Z → ℂ} {d : Z → ℝ} {K : Z → I → I → ℝ}

omit [MeasurableSpace Z] in
theorem lower_point {V : Z → ℂ} (hV : ∀ z, ‖V z‖ ≤ 1) (hm : agrees K V)
    (hk : ∀ z f, 0 ≤ form (K z) f) (hd : ∀ z, 1 ≤ d z) (F : I → Z → ℂ) (z : Z)
    {a : ℝ} (ha : 0 ≤ a) :
    2 * a * (∑ i, (F i z * V z).re) ≤
      a ^ 2 * d z + localForm d K F z := by
  have hp : 0 < d z := lt_of_lt_of_le zero_lt_one (hd z)
  have he : 0 ≤ localForm d K F z :=
    mul_nonneg (div_nonneg zero_le_one hp.le) (hk _ _)
  have h := point_pairing (fun i => F i z) (hV z) (hm z) zero_le_one hp
  simp only [one_mul, sum_mul, Complex.re_sum] at h
  change (∑ i, (F i z * V z).re) ≤ Real.sqrt (d z) * Real.sqrt (localForm d K F z) at h
  apply le_trans (mul_le_mul_of_nonneg_left h (mul_nonneg (by norm_num) ha))
  have hs := sq_nonneg (a * Real.sqrt (d z) - Real.sqrt (localForm d K F z))
  rw [sub_sq, mul_pow, Real.sq_sqrt hp.le, Real.sq_sqrt he] at hs
  linarith only [hs]

theorem lower_total [IsFiniteMeasure μ] {V : Z → ℂ}
    (hF : ∀ i, Square μ (F i)) (hmask : Mask K) (hV' : Measurable V)
    (hV : ∀ z, ‖V z‖ ≤ 1) (hm : agrees K V) (hk : ∀ z f, 0 ≤ form (K z) f)
    (hd : Measurable d) (hd' : Integrable d μ) (hu : ∀ z, 1 ≤ d z)
    (hw : (∫ z, d z ∂μ) ≤ 4)
    {a : ℝ} (ha : 0 ≤ a) (h : a ≤ ∑ i, ∫ z, (F i z * V z).re ∂μ) :
    a ^ 2 ≤ 4 * ∑ i, ∑ j, entry μ d K F i j := by
  have hp (i : I) : Integrable (fun z => (F i z * V z).re) μ := by
    simp_rw [mul_comm _ (V _)]
    exact ((hF i).bounded_mul hV' hV).integrable.re
  let t := a / 4
  have ht : 0 ≤ t := div_nonneg ha (by norm_num)
  have hs := integral_mono
    ((integrable_finset_sum univ fun i _ => hp i).const_mul (2 * t))
    ((hd'.const_mul (t^2)).add (form_int hF hmask hd hu))
    (fun z => lower_point hV hm hk hu F z ht)
  simp only [Pi.add_apply] at hs
  rw [integral_const_mul, integral_finset_sum univ fun i _ => hp i,
    integral_add (hd'.const_mul (t^2)) (form_int hF hmask hd hu),
    integral_const_mul, form_eq hF hmask hd hu] at hs
  have hlo := mul_le_mul_of_nonneg_left h (mul_nonneg (show (0 : ℝ) ≤ 2 by norm_num) ht)
  have hhi := mul_le_mul_of_nonneg_left hw (sq_nonneg t)
  dsimp only [t] at hs hlo hhi
  linarith only [hs, hlo, hhi]

end CircleLists.Integral
