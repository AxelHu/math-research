import CommonStates.Extremal

/-!
# The equality case at the essential supremum
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
noncomputable section

namespace CommonStates

universe u v

variable {Ω : Type u} {S : Type v} [MeasurableSpace Ω] [MeasurableSpace S]


namespace Density

variable {e : Experiment Ω S} (d : Density e) [MeasurableSingletonClass S]

theorem essSup_eq_iff_saturated :
    eLpNorm d.h ∞ e.q = (e.positive.ncard : ℝ≥0∞) ↔ d.saturated := by
  constructor
  · intro heq
    have hm : MemLp d.h ∞ e.q := ⟨d.integrable.aestronglyMeasurable, by rw [heq]; finiteness⟩
    have h2 : MemLp d.h 2 e.q := hm.mono_exponent le_top
    have hb : ∀ᵐ x ∂e.q, d.h x ≤ (e.positive.ncard : ℝ) := by
      filter_upwards [d.nonneg, ae_le_eLpNormEssSup (f := d.h) (μ := e.q)] with x hx hy
      rw [← eLpNorm_exponent_top, heq, Real.enorm_eq_ofReal hx,
        ENNReal.ofReal_le_iff_le_toReal (by finiteness), ENNReal.toReal_natCast] at hy
      exact hy
    have hen := le_antisymm (d.energy_le_bound h2 hb) (d.ncard_le_energy h2)
    let m : ℝ := e.positive.ncard
    let f (x : Ω) := m * d.h x - d.h x ^ 2
    have hi : Integrable f e.q := (d.integrable.const_mul m).sub h2.integrable_sq
    have hpos : 0 ≤ᶠ[ae e.q] f := by
      filter_upwards [d.nonneg, hb] with x hx hy
      exact sub_nonneg.mpr ((sq _).le.trans (mul_le_mul_of_nonneg_right hy hx))
    have hz : (∫ x, f x ∂e.q) = 0 := by
      unfold f
      rw [integral_sub (d.integrable.const_mul m) h2.integrable_sq, integral_const_mul,
        d.integral_one, mul_one]
      exact sub_eq_zero.mpr hen.symm
    have ht := (integral_eq_zero_iff_of_nonneg_ae hpos hi).mp hz
    filter_upwards [ht] with x hx
    change m * d.h x - d.h x ^ 2 = 0 at hx
    rw [sq, ← sub_mul, mul_eq_zero] at hx
    exact hx.symm.imp_right fun h => (sub_eq_zero.mp h).symm
  · intro hs
    refine le_antisymm ?_ (d.state_essSup (d.saturated_top hs)).2
    rw [eLpNorm_exponent_top, ← ENNReal.ofReal_natCast]
    exact eLpNormEssSup_le_of_ae_bound (d.saturated_bound hs)

theorem essSup_eq_iff_diagonal_uniform (hm : MemLp d.h ∞ e.q) :
    eLpNorm d.h ∞ e.q = (e.positive.ncard : ℝ≥0∞) ↔
      d.h =ᵐ[e.q] e.fullDiagonal ∧ ∀ s ∈ e.positive, (e.mass s)⁻¹ = (e.positive.ncard : ℝ) :=
  d.essSup_eq_iff_saturated.trans
    (d.saturated_iff_diagonal_uniform (hm.mono_exponent le_top))

end Density

end CommonStates
