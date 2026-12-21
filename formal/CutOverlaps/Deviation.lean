import CutOverlaps.Peak

/-! A local one-sided deviation bound plus a bound for the
global mean implies an absolute deviation bound. -/

noncomputable section
open Set MeasureTheory Filter Topology
namespace CutOverlaps

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Ω → ℝ} {a b : ℝ}

theorem deviation (mf : Measurable f) (it : Integrable f μ)
    (low : ∀ B, MeasurableSet B → μ.real B * a ≤ (∫ x in B, f x ∂μ) + b) :
    (∫ x, |f x-a| ∂μ) ≤ (∫ x, f x ∂μ) - a + 2*b := by
  let B := {x | f x < a}
  have mB : MeasurableSet B := measurableSet_lt mf measurable_const
  have eq (x : Ω) : |f x - a| = f x-a + 2*B.indicator (fun y => a-f y) x := by
    by_cases h : f x < a
    · rw [indicator_of_mem (show x ∈ B from h),abs_of_neg (sub_neg.mpr h)]
      ring
    rw [indicator_of_notMem (show x ∉ B from h),abs_of_nonneg (sub_nonneg.mpr (not_lt.mp h))]
    ring
  have int : Integrable (fun x => a-f x) μ := (integrable_const _).sub it
  simp_rw [eq]
  rw [integral_add (show Integrable (fun x => f x-a) μ from it.sub (integrable_const _)) ((int.indicator mB).const_mul _),
    integral_sub it (integrable_const _),integral_const,probReal_univ,one_smul,
    integral_const_mul,integral_indicator mB,integral_sub (integrable_const _).integrableOn
      it.integrableOn,setIntegral_const,smul_eq_mul]
  linarith only [low B mB]

theorem normalized_deviation {L : ℝ} (pos : 0 < L)
    (mf : Measurable f) (it : Integrable f μ)
    (low : ∀ B, MeasurableSet B → μ.real B * (a*L) ≤ (∫ x in B, f x ∂μ) + 3*b*L) :
    (∫ x, |f x/L-a| ∂μ) ≤ (∫ x, f x ∂μ)/L - a + 6*b := by
  have eq (x : Ω) : |f x/L-a| = |f x-a*L|/L := by
    rw [←show |(f x-a*L)/L| = |f x-a*L| / L by rw [abs_div,abs_of_pos pos],
      sub_div,mul_div_cancel_right₀ _ pos.ne']
  simp_rw [eq]
  rw [integral_div]
  have bound := deviation mf it low
  refine (div_le_div_of_nonneg_right bound pos.le).trans_eq ?_
  field_simp
  ring

end CutOverlaps
