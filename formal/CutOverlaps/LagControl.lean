import CutOverlaps.LagAlignment
import MobiusOverlaps.Bidirectional

/-! Use reverse absolute continuity only on bounded
observations. There is no sum of errors over future
positions, because the row has already been clipped. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts
open scoped ENNReal
namespace CutOverlaps.Lags

variable {X : Type*} [MeasurableSpace X] {P Q : Measure X}
    [IsFiniteMeasure P] [IsFiniteMeasure Q] {D ε a : ℝ}

theorem unit_transfer (cut : Controls P Q D ε) (large : 0 ≤ D) (pos : 0 ≤ ε)
    {f : X → ℝ} (meas : Measurable f) (nn : ∀ x, 0 ≤ f x) (bound : ∀ x, f x ≤ 1) :
    (∫ x, f x ∂Q) ≤ D * (∫ x, f x ∂P) + ε := by
  have good (μ : Measure X) [IsFiniteMeasure μ] : Integrable f μ := by
    refine Integrable.of_bound meas.aestronglyMeasurable 1 ?_
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_nonneg (nn x)]
    exact bound x
  have le := cut (fun x => ENNReal.ofReal (f x)) meas.ennreal_ofReal
    (fun x => ENNReal.ofReal_le_one.mpr (bound x))
  rw [←ofReal_integral_eq_lintegral_ofReal (good Q) (.of_forall nn),
    ←ofReal_integral_eq_lintegral_ofReal (good P) (.of_forall nn)] at le
  have real := ENNReal.toReal_mono (by finiteness) le
  rw [ENNReal.toReal_add (by finiteness) (by finiteness),ENNReal.toReal_mul,
    ENNReal.toReal_ofReal large,ENNReal.toReal_ofReal pos,
    ENNReal.toReal_ofReal (integral_nonneg nn),ENNReal.toReal_ofReal (integral_nonneg nn)] at real
  exact real

theorem clipped_transfer (cut : Controls P Q D ε) (large : 0 ≤ D) (pos : 0 ≤ ε)
    (width : 0 < a) {f : X → ℝ} (meas : Measurable f)
    (nn : ∀ x, 0 ≤ f x) (bound : ∀ x, f x ≤ a) :
    (∫ x, f x ∂Q) ≤ D * (∫ x, f x ∂P) + ε*a := by
  have le := unit_transfer cut large pos (meas.div_const a)
    (fun x => div_nonneg (nn x) width.le) (fun x => (div_le_one width).mpr (bound x))
  rw [integral_div,integral_div,←mul_div_assoc,div_le_iff₀ width,add_mul,
    div_mul_cancel₀ _ width.ne'] at le
  exact le

end CutOverlaps.Lags
