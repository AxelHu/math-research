import CommonStates.Convex

/-!
# Native finite-power and essential-supremum bounds
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
noncomputable section

namespace CommonStates

universe u v

variable {Ω : Type u} {S : Type v} [MeasurableSpace Ω] [MeasurableSpace S]


namespace Density

variable {e : Experiment Ω S} (d : Density e)

theorem integral_one : (∫ x, d.h x ∂e.q) = 1 := by
  simpa only [setIntegral_univ, probReal_univ] using d.represent univ MeasurableSet.univ

theorem integrable_power {u : ℝ} (hu : 0 ≤ u) (hm : MemLp d.h (ENNReal.ofReal u) e.q) :
    Integrable (fun x => d.h x ^ u) e.q := by
  have hi := hm.integrable_norm_rpow'
  rw [ENNReal.toReal_ofReal hu] at hi
  refine hi.congr ?_
  filter_upwards [d.nonneg] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg hx]

theorem energy_le_bound (h2 : MemLp d.h 2 e.q) {C : ℝ}
    (hb : ∀ᵐ x ∂e.q, d.h x ≤ C) : d.energy ≤ C := by
  calc
    d.energy ≤ ∫ x, C * d.h x ∂e.q := by
      refine integral_mono_ae h2.integrable_sq (d.integrable.const_mul C) ?_
      filter_upwards [d.nonneg, hb] with x hx hbx
      exact (sq (d.h x)).le.trans (mul_le_mul_of_nonneg_right hbx hx)
    _ = C := by rw [integral_const_mul, d.integral_one, mul_one]

variable [MeasurableSingletonClass S]

theorem state_moment {u : ℝ} (hu : 2 ≤ u) (hm : MemLp d.h (ENNReal.ofReal u) e.q) :
    ∃ J : Finset S, (J : Set S) = e.positive ∧
      (J.card : ℝ) ^ (u - 1) ≤ ∑ s ∈ J, e.mass s ^ (2 - u) ∧
      (∑ s ∈ J, e.mass s ^ (2 - u)) ≤ ∫ x, d.h x ^ u ∂e.q := by
  have h2 : MemLp d.h 2 e.q := hm.mono_exponent (by
    simpa only [ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal hu)
  have hf := d.finite_positive h2
  have hJ : ∀ s ∈ hf.toFinset, 0 < e.mass s := fun _ hs => hf.mem_toFinset.mp hs
  exact ⟨hf.toFinset, hf.coe_toFinset, e.card_rpow_le_sum _ hJ hu,
    d.sum_le_moment _ hJ (by linarith) (d.integrable_power (by linarith) hm)⟩

theorem state_essSup (hm : MemLp d.h ∞ e.q) :
    e.positive.Finite ∧ (e.positive.ncard : ℝ≥0∞) ≤ eLpNorm d.h ∞ e.q := by
  have h2 : MemLp d.h 2 e.q := hm.mono_exponent le_top
  have hn : eLpNorm d.h ∞ e.q ≠ ∞ := hm.eLpNorm_ne_top
  have hb : ∀ᵐ x ∂e.q, d.h x ≤ (eLpNorm d.h ∞ e.q).toReal := by
    filter_upwards [d.nonneg, ae_le_eLpNormEssSup (f := d.h) (μ := e.q)] with x hx hbx
    rw [← ENNReal.ofReal_le_iff_le_toReal hn, ← Real.enorm_eq_ofReal hx, eLpNorm_exponent_top]
    exact hbx
  refine ⟨d.finite_positive h2, ?_⟩
  rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_le_iff_le_toReal hn]
  exact (d.ncard_le_energy h2).trans (d.energy_le_bound h2 hb)

end Density

end CommonStates
