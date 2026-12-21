import CommonStates.Test
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Values in the sharp case

The moment, the moment about one, and the relative entropy are evaluated
for all finite diagonal laws, without any uniformity of the state masses.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
noncomputable section

namespace CommonStates

universe u v

variable {Ω : Type u} {S : Type v} [MeasurableSpace Ω] [MeasurableSpace S]


namespace Experiment

variable (e : Experiment Ω S) [MeasurableSingletonClass S]

theorem integral_rpow_q (J : Finset S) (hJ : ∀ s ∈ J, 0 < e.mass s)
    {u : ℝ} (hu : 0 < u) :
    (∫ x, e.diagonal J x ^ u ∂e.q) = ∑ s ∈ J, e.mass s ^ (2 - u) := by
  rw [e.integral_test e.q J (fun z => z ^ u), Real.zero_rpow hu.ne', zero_add]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [e.mass_cell_q, sub_zero, Real.rpow_sub (hJ s hs),
    Real.rpow_two, Real.inv_rpow (hJ s hs).le, div_eq_mul_inv]

theorem integral_rpow_p (J : Finset S) (hJ : ∀ s ∈ J, 0 < e.mass s)
    {u : ℝ} (hu : 1 < u) :
    (∫ x, e.diagonal J x ^ (u - 1) ∂e.p) = ∑ s ∈ J, e.mass s ^ (2 - u) := by
  rw [e.integral_test e.p J (fun z => z ^ (u - 1)), Real.zero_rpow (sub_pos.mpr hu).ne', zero_add]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [e.mass_cell_p, sub_zero, Real.inv_rpow (hJ s hs).le,
    show 2 - u = 1 - (u - 1) by ring, Real.rpow_sub (hJ s hs) 1 (u - 1),
    Real.rpow_one, div_eq_mul_inv]

theorem integral_centered_q (J : Finset S) (u : ℝ) :
    (∫ x, |e.diagonal J x - 1| ^ u ∂e.q) =
      1 - (∑ s ∈ J, e.mass s ^ 2) + ∑ s ∈ J, e.mass s ^ 2 * |(e.mass s)⁻¹ - 1| ^ u := by
  rw [e.integral_test e.q J (fun z => |z - 1| ^ u)]
  simp only [zero_sub, abs_neg, abs_one, Real.one_rpow, e.mass_cell_q, mul_sub, mul_one,
    Finset.sum_sub_distrib]
  ring

theorem integral_log_q (J : Finset S) :
    (∫ x, e.diagonal J x * Real.log (e.diagonal J x) ∂e.q) =
      ∑ s ∈ J, e.mass s * Real.log ((e.mass s)⁻¹) := by
  rw [e.integral_test e.q J (fun z => z * Real.log z), zero_mul, zero_add]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [e.mass_cell_q, sub_zero]
  by_cases hm : e.mass s = 0
  · simp [hm]
  · field_simp

end Experiment

namespace Density

variable {e : Experiment Ω S} (d : Density e) [MeasurableSingletonClass S]

theorem sharp_statistics (h2 : MemLp d.h 2 e.q) (heq : d.energy = e.positive.ncard)
    {u : ℝ} (hu : 0 < u) :
    ∃ J : Finset S, (J : Set S) = e.positive ∧
      (∫ x, d.h x ^ u ∂e.q) = ∑ s ∈ J, e.mass s ^ (2 - u) ∧
      (∫ x, |d.h x - 1| ^ u ∂e.q) =
        1 - (∑ s ∈ J, e.mass s ^ 2) + ∑ s ∈ J, e.mass s ^ 2 * |(e.mass s)⁻¹ - 1| ^ u ∧
      (∫ x, d.h x * Real.log (d.h x) ∂e.q) = ∑ s ∈ J, e.mass s * Real.log ((e.mass s)⁻¹) := by
  have hf := d.finite_positive h2
  have hJ : ∀ s ∈ hf.toFinset, 0 < e.mass s := fun _ hs => hf.mem_toFinset.mp hs
  have h := (d.energy_eq_ncard_iff h2).mp heq
  rw [← e.diagonal_all hf.toFinset hf.coe_toFinset] at h
  refine ⟨hf.toFinset, hf.coe_toFinset, ?_, ?_, ?_⟩
  · rw [← e.integral_rpow_q hf.toFinset hJ hu]
    exact integral_congr_ae (h.fun_comp fun z => z ^ u)
  · rw [← e.integral_centered_q hf.toFinset u]
    exact integral_congr_ae (h.fun_comp fun z => |z - 1| ^ u)
  · rw [← e.integral_log_q hf.toFinset]
    exact integral_congr_ae (h.fun_comp fun z => z * Real.log z)

end Density

end CommonStates
