import CommonStates.Bounds
import CommonStates.Law
import Mathlib.MeasureTheory.Measure.Count

/-!
# Infinite states and infinite moments

The counting measure and the nonnegative integral take values in the
extended nonnegative reals. There is no integrability assumption on the
power, so the inequality still holds literally for an infinite moment.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
noncomputable section

namespace CommonStates

universe u v

variable {Ω : Type u} {S : Type v} [MeasurableSpace Ω] [MeasurableSpace S]


namespace Density

variable {e : Experiment Ω S} (d : Density e)

def moment (u : ℝ) : ℝ≥0∞ := ∫⁻ x, (ENNReal.ofReal (d.h x)) ^ u ∂e.q

theorem memLp_of_moment_ne_top {u : ℝ} (hu : 0 < u) (hf : d.moment u ≠ ∞) :
    MemLp d.h (ENNReal.ofReal u) e.q := by
  refine ⟨d.integrable.aestronglyMeasurable, ?_⟩
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hu).ne'
    ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hu.le]
  apply ENNReal.rpow_lt_top_of_nonneg (by positivity)
  have hnorm : (∫⁻ x, ‖d.h x‖ₑ ^ u ∂e.q) = d.moment u := by
    apply lintegral_congr_ae
    filter_upwards [d.nonneg] with x hx
    rw [Real.enorm_eq_ofReal hx]
  rwa [hnorm]

theorem moment_eq_of_memLp {u : ℝ} (hu : 0 ≤ u) (hm : MemLp d.h (ENNReal.ofReal u) e.q) :
    d.moment u = ENNReal.ofReal (∫ x, d.h x ^ u ∂e.q) := by
  have h0 : 0 ≤ᶠ[ae e.q] fun x => d.h x ^ u :=
    d.nonneg.mono fun _ hx => Real.rpow_nonneg hx _
  rw [ofReal_integral_eq_lintegral_ofReal (d.integrable_power hu hm) h0]
  apply lintegral_congr_ae
  filter_upwards [d.nonneg] with x hx
  rw [ENNReal.ofReal_rpow_of_nonneg hx hu]

variable [MeasurableSingletonClass S]

theorem count_le_moment {u : ℝ} (hu : 2 ≤ u) :
    Measure.count e.positive ≤ d.moment u ^ (1 / (u - 1)) := by
  have hu0 : 0 < u := by linarith
  have hu1 : 0 < u - 1 := by linarith
  rw [one_div, ENNReal.le_rpow_inv_iff hu1]
  by_cases hf : d.moment u = ∞
  · exact hf.symm ▸ le_top
  have hm := d.memLp_of_moment_ne_top hu0 hf
  obtain ⟨J, hJ, hc, hs⟩ := d.state_moment hu hm
  have hh := ENNReal.ofReal_le_ofReal (hc.trans hs)
  rw [← ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg _) hu1.le, ENNReal.ofReal_natCast] at hh
  rw [← hJ, Measure.count_apply_finset, d.moment_eq_of_memLp hu0.le hm]
  exact hh

theorem count_le_essSup :
    Measure.count e.positive ≤ eLpNorm d.h ∞ e.q := by
  by_cases hf : eLpNorm d.h ∞ e.q = ∞
  · rw [hf]
    exact le_top
  obtain ⟨hfin, hb⟩ := d.state_essSup ⟨d.integrable.aestronglyMeasurable, lt_of_le_of_ne le_top hf⟩
  rw [Measure.count_apply_finite e.positive hfin]
  rwa [Set.ncard_eq_toFinset_card _ hfin] at hb

end Density

namespace Experiment

variable (e : Experiment Ω S) [MeasurableSingletonClass S]

theorem count_le_rnDeriv_moment (hp : e.p ≪ e.q) {u : ℝ} (hu : 2 ≤ u) :
    Measure.count e.positive ≤ (∫⁻ x, (e.p.rnDeriv e.q x) ^ u ∂e.q) ^ (1 / (u - 1)) := by
  have he : (e.rn hp).moment u = ∫⁻ x, (e.p.rnDeriv e.q x) ^ u ∂e.q := by
    apply lintegral_congr_ae
    filter_upwards [Measure.rnDeriv_lt_top e.p e.q] with x hx
    change ENNReal.ofReal (e.p.rnDeriv e.q x).toReal ^ u = _
    rw [ENNReal.ofReal_toReal hx.ne]
  rw [← he]
  exact (e.rn hp).count_le_moment hu

theorem count_le_rnDeriv_square (hp : e.p ≪ e.q) :
    Measure.count e.positive ≤ ∫⁻ x, (e.p.rnDeriv e.q x) ^ 2 ∂e.q := by
  have hh := e.count_le_rnDeriv_moment hp (le_refl (2 : ℝ))
  rw [show (1 : ℝ) / (2 - 1) = 1 by norm_num, ENNReal.rpow_one] at hh
  simpa only [ENNReal.rpow_two] using hh

end Experiment

end CommonStates
