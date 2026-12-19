import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import JointCap.Test

noncomputable section

open MeasureTheory Real Filter Topology
open scoped ENNReal

namespace JointCap

variable {V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-! Turning a dominating finite measure into a single equivalent density.
No inverse images of null sets under the affine branches are needed. -/

namespace Test

variable {W : Type*} [MeasurableSpace W] {μ M : Measure W} {q : ℝ}

def reverse (μ M : Measure W) (hq : 1 < q) : Test W where
  val x := min 1 (μ.rnDeriv M x).toReal ^ (q - 1)⁻¹
  measurable := (measurable_const.min (Measure.measurable_rnDeriv μ M).ennreal_toReal).pow_const _
  nonneg := fun _ => Real.rpow_nonneg (le_min zero_le_one ENNReal.toReal_nonneg) _
  bounded := fun _ => Real.rpow_le_one (le_min zero_le_one ENNReal.toReal_nonneg)
    (min_le_left _ _) (inv_nonneg.mpr (sub_nonneg.mpr hq.le))

variable [IsFiniteMeasure μ] [IsFiniteMeasure M]

theorem reverse_pos (h : μ ≤ M) (hq : 1 < q) :
    ∀ᵐ x ∂μ, 0 < (reverse μ M hq).val x := by
  have hfree := Measure.rnDeriv_pos (Measure.absolutelyContinuous_of_le h)
  have hfinite := (Measure.rnDeriv_lt_top μ M).filter_mono (ae_mono h)
  filter_upwards [hfree, hfinite] with x hx hx'
  exact Real.rpow_pos_of_pos
    (lt_min zero_lt_one (ENNReal.toReal_pos hx.ne' hx'.ne)) _

omit [IsFiniteMeasure μ] in
theorem reverse_pow (h : μ ≤ M) (hq : 1 < q) :
    ∀ᵐ x ∂M, (reverse μ M hq).val x ^ (q - 1) = (μ.rnDeriv M x).toReal := by
  filter_upwards [Measure.rnDeriv_le_one_of_le h] with x hx
  have hu : (μ.rnDeriv M x).toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top (show μ.rnDeriv M x ≤ 1 from hx)
  change (min 1 (μ.rnDeriv M x).toReal ^ (q - 1)⁻¹) ^ (q - 1) = _
  rw [min_eq_right hu, Real.rpow_inv_rpow ENNReal.toReal_nonneg (sub_pos.mpr hq).ne']

omit [IsFiniteMeasure μ] in
theorem reverse_identity (h : μ ≤ M) (hq : 1 < q) :
    ∀ᵐ x ∂M, (reverse μ M hq).val x ^ q =
      (μ.rnDeriv M x).toReal * (reverse μ M hq).val x := by
  filter_upwards [reverse_pow h hq] with x hx
  rw [← hx]
  have hh := Real.rpow_add_of_nonneg ((reverse μ M hq).nonneg x)
    (sub_nonneg.mpr hq.le) zero_le_one
  simpa only [sub_add_cancel, Real.rpow_one] using hh

theorem reverse_integrable (h : μ ≤ M) (hq : 1 < q) :
    Integrable (fun x => (reverse μ M hq).val x ^ (1 - q)) μ := by
  apply (integrable_toReal_rnDeriv_mul_iff (Measure.absolutelyContinuous_of_le h)).mp
  have hm := (Measure.measurable_rnDeriv μ M).ennreal_toReal.mul
    ((reverse μ M hq).measurable.pow_const (1 - q))
  apply Integrable.of_bound hm.aestronglyMeasurable 1
  filter_upwards [reverse_pow h hq] with x hx
  rw [← hx, show 1 - q = -(q - 1) by ring, Real.rpow_neg ((reverse μ M hq).nonneg x)]
  by_cases hz : (reverse μ M hq).val x ^ (q - 1) = 0
  · simp [hz]
  · simp [mul_inv_cancel₀ hz]

def onSet (f : Test W) {s : Set W} (hs : MeasurableSet s) : Test W where
  val := s.indicator f.val
  measurable := f.measurable.indicator hs
  nonneg := fun _ => Set.indicator_nonneg (fun x _ => f.nonneg x) _
  bounded := fun x => by
    by_cases hx : x ∈ s
    · simpa only [Set.indicator_of_mem hx] using f.bounded x
    · simp [hx]

omit [IsFiniteMeasure μ] in
theorem avg_onSet (f : Test W) {s : Set W} (hs : MeasurableSet s) :
    (f.onSet hs).avg μ = ∫ x in s, f.val x ∂μ :=
  integral_indicator hs

theorem reverse_test (h : μ ≤ M) (hq : 1 < q) {s : Set W} (hs : MeasurableSet s) :
    (((reverse μ M hq).onSet hs).power (zero_lt_one.trans hq).le).avg M =
      ((reverse μ M hq).onSet hs).avg μ := by
  rw [avg, avg, ← integral_toReal_rnDeriv_mul (Measure.absolutelyContinuous_of_le h)]
  apply integral_congr_ae
  filter_upwards [reverse_identity h hq] with x hx
  change (s.indicator _ x) ^ q = _ * s.indicator _ x
  by_cases hm : x ∈ s
  · simpa only [Set.indicator_of_mem hm] using hx
  · simp [hm, Real.zero_rpow (zero_lt_one.trans hq).ne']

end Test

end JointCap
