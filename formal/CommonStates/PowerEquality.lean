import CommonStates.Extremal

/-!
# Equality above the threshold

Under the joint law the mean of the original density is the quadratic
energy. Strict Jensen there makes all positive density values equal
when the high moment is minimal.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
noncomputable section

namespace CommonStates

universe u v

variable {Ω : Type u} {S : Type v} [MeasurableSpace Ω] [MeasurableSpace S]


namespace Density

variable {e : Experiment Ω S} (d : Density e)

theorem change_measure {g f : Ω → ℝ} (hf : Integrable f e.q)
    (hgf : ∀ᵐ x ∂e.q, d.h x * g x = f x) :
    Integrable g e.p ∧ (∫ x, g x ∂e.p) = ∫ x, f x ∂e.q := by
  have hh : (fun x => (e.p.rnDeriv e.q x).toReal • g x) =ᵐ[e.q] f := by
    filter_upwards [d.unique (e.rn d.ac), hgf] with x hx he
    change d.h x = (e.p.rnDeriv e.q x).toReal at hx
    rw [smul_eq_mul, ← hx]
    exact he
  exact ⟨(integrable_rnDeriv_smul_iff d.ac).mp (hf.congr hh.symm),
    (integral_rnDeriv_smul d.ac).symm.trans (integral_congr_ae hh)⟩

theorem saturated_of_joint_constant
    (hc : ∀ᵐ x ∂e.p, d.h x = (e.positive.ncard : ℝ)) : d.saturated := by
  have hp := Measure.withDensity_rnDeriv_eq e.p e.q d.ac
  have h := (ae_withDensity_iff (μ := e.q) (p := fun x => d.h x = (e.positive.ncard : ℝ))
    (Measure.measurable_rnDeriv e.p e.q)).mp (by rw [hp]; exact hc)
  filter_upwards [h, d.unique (e.rn d.ac)] with x hx hr
  change d.h x = (e.p.rnDeriv e.q x).toReal at hr
  by_cases hz : d.h x = 0
  · exact .inl hz
  · rw [hr] at hz
    exact .inr (hx (ENNReal.toReal_ne_zero.mp hz).1)

theorem moment_of_saturated (hs : d.saturated) {u : ℝ} (hu : 1 < u) :
    (∫ x, d.h x ^ u ∂e.q) = (e.positive.ncard : ℝ) ^ (u - 1) := by
  have hmul : (fun x => d.h x ^ u) =ᵐ[e.q]
      fun x => (e.positive.ncard : ℝ) ^ (u - 1) * d.h x := by
    filter_upwards [hs] with x hx
    rcases hx with h | h
    · rw [h, Real.zero_rpow (by linarith : u ≠ 0), mul_zero]
    · rw [h, ← Real.rpow_add_one' (Nat.cast_nonneg _) (by linarith : u - 1 + 1 ≠ 0),
        sub_add_cancel]
  rw [integral_congr_ae hmul, integral_const_mul, d.integral_one, mul_one]

variable [MeasurableSingletonClass S]

theorem moment_eq_iff_saturated {u : ℝ} (hu : 2 < u)
    (hm : MemLp d.h (ENNReal.ofReal u) e.q) :
    (∫ x, d.h x ^ u ∂e.q) = (e.positive.ncard : ℝ) ^ (u - 1) ↔ d.saturated := by
  refine ⟨?_, fun hs => d.moment_of_saturated hs (by linarith)⟩
  intro heq
  have h2 : MemLp d.h 2 e.q := hm.mono_exponent (by
    simpa only [ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal hu.le)
  have hp : 1 < u - 1 := by linarith
  have hp0 : 0 < u - 1 := by linarith
  obtain ⟨hi, hmean⟩ := d.change_measure (g := d.h) h2.integrable_sq
    (Eventually.of_forall fun x => (sq _).symm)
  obtain ⟨hi', hmoment⟩ := d.change_measure (g := fun x => d.h x ^ (u - 1))
    (d.integrable_power (by linarith) hm) (by
      filter_upwards [d.nonneg] with x hx
      rw [mul_comm, ← Real.rpow_add_one' hx (by linarith : u - 1 + 1 ≠ 0), sub_add_cancel])
  have hle := d.ncard_le_energy h2
  have hn := (Nat.cast_nonneg (α := ℝ) _).trans hle
  have h0 : ∀ᵐ x ∂e.p, d.h x ∈ Ici (0 : ℝ) := d.ac.ae_le d.nonneg
  have hcont := (Real.continuous_rpow_const hp0.le).continuousOn (s := Ici 0)
  have hs := (strictConvexOn_rpow hp).ae_eq_const_or_map_average_lt
    hcont isClosed_Ici h0 hi hi'
  rw [average_eq_integral, average_eq_integral, hmean, hmoment, heq] at hs
  have hc := hs.resolve_right (not_lt.mpr (Real.rpow_le_rpow (Nat.cast_nonneg _) hle hp0.le))
  have hj := (convexOn_rpow hp.le).map_integral_le hcont isClosed_Ici h0 hi hi'
  rw [hmean, hmoment, heq] at hj
  have he : d.energy = (e.positive.ncard : ℝ) :=
    le_antisymm ((Real.rpow_le_rpow_iff hn (Nat.cast_nonneg _) hp0).mp hj) hle
  apply d.saturated_of_joint_constant
  filter_upwards [hc] with x hx
  exact hx.trans he

theorem moment_eq_iff_diagonal_uniform {u : ℝ} (hu : 2 < u)
    (hm : MemLp d.h (ENNReal.ofReal u) e.q) :
    (∫ x, d.h x ^ u ∂e.q) = (e.positive.ncard : ℝ) ^ (u - 1) ↔
      d.h =ᵐ[e.q] e.fullDiagonal ∧ ∀ s ∈ e.positive, (e.mass s)⁻¹ = (e.positive.ncard : ℝ) := by
  have h2 : MemLp d.h 2 e.q := hm.mono_exponent (by
    simpa only [ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal hu.le)
  exact (d.moment_eq_iff_saturated hu hm).trans (d.saturated_iff_diagonal_uniform h2)

end Density

end CommonStates
