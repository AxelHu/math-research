import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Data.ENNReal.Inv

/-! The moment bound passes to the actual measure of a large-value set.
No analytic decay of the moment is assumed by the kernel. -/

open MeasureTheory Set
open scoped ENNReal

namespace PeakFlat.Moment

variable {X : Type*} [MeasurableSpace X]

/-- A measurable large-value subset of D has measure at most the moment
over D divided by the threshold power. This applies with D a Fourier ball
and f the modulus of the transform. -/
theorem volume_le_moment (μ : Measure X) (D : Set X) (f : X → ℝ≥0∞)
    (s : ℝ≥0∞) (hs : s ≠ 0) (hs' : s ≠ ∞) (m : ℕ)
    (hS : MeasurableSet (D ∩ {x | s < f x})) :
    μ (D ∩ {x | s < f x}) ≤ (∫⁻ x in D, f x^m ∂μ) / s^m := by
  let S := D ∩ {x | s < f x}
  have hn : s^m ≠ 0 := pow_ne_zero _ hs
  have hf : s^m ≠ ∞ := ENNReal.pow_ne_top hs'
  apply (ENNReal.le_div_iff_mul_le (Or.inl hn) (Or.inl hf)).mpr
  change μ S * s^m ≤ ∫⁻ x in D, f x^m ∂μ
  calc
    _ = ∫⁻ _ in S, s^m ∂μ := by rw [lintegral_const,Measure.restrict_apply_univ,mul_comm]
    _ ≤ ∫⁻ x in S, f x^m ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hS] with x hx
      exact pow_le_pow_left' hx.2.le _
    _ ≤ _ := lintegral_mono' (Measure.restrict_mono inter_subset_left le_rfl) le_rfl

end PeakFlat.Moment
