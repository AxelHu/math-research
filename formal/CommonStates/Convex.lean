import CommonStates.Sharp
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Higher moments

Jensen on each independent cell gives the power bound in terms of the
individual state masses. Jensen under the joint law applied to the
selected diagonal gives the bound in terms of the cardinality alone.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
noncomputable section

namespace CommonStates

universe u v

variable {Ω : Type u} {S : Type v} [MeasurableSpace Ω] [MeasurableSpace S]


namespace Experiment

variable (e : Experiment Ω S) [MeasurableSingletonClass S]

theorem card_rpow_le_sum (J : Finset S) (hJ : ∀ s ∈ J, 0 < e.mass s)
    {u : ℝ} (hu : 2 ≤ u) :
    (J.card : ℝ) ^ (u - 1) ≤ ∑ s ∈ J, e.mass s ^ (2 - u) := by
  have hu1 : 1 ≤ u - 1 := by linarith
  rw [← e.integral_rpow_p J hJ (by linarith : 1 < u), ← e.integral_diagonal_p J hJ]
  exact (convexOn_rpow hu1).map_integral_le
    (Real.continuous_rpow_const (zero_le_one.trans hu1)).continuousOn isClosed_Ici
    (Eventually.of_forall fun x => e.diagonal_nonneg J x)
    (e.integrable_test e.p J id) (e.integrable_test e.p J (fun z => z ^ (u - 1)))

theorem sum_cells_le_integral (J : Finset S) {f : Ω → ℝ} (hi : Integrable f e.q)
    (h0 : ∀ᵐ x ∂e.q, 0 ≤ f x) :
    (∑ s ∈ J, ∫ x in e.cell s, f x ∂e.q) ≤ ∫ x, f x ∂e.q := by
  have ht : ∀ s ∈ J, Integrable ((e.cell s).indicator f) e.q :=
    fun s _ => hi.indicator (e.measurable_cell s)
  calc
    _ = ∫ x, ∑ s ∈ J, (e.cell s).indicator f x ∂e.q := by
      rw [integral_finset_sum J ht]
      exact Finset.sum_congr rfl fun s _ => (integral_indicator (e.measurable_cell s)).symm
    _ ≤ _ := by
      refine integral_mono_ae (integrable_finset_sum J ht) hi ?_
      filter_upwards [h0] with x hx
      change ∑ s ∈ J, (e.cell s).indicator f x ≤ f x
      by_cases h : ∃ s ∈ J, x ∈ e.cell s
      · obtain ⟨s, hs, hxs⟩ := h
        exact (e.sum_cells_of_mem J (fun _ => f) hs hxs).le
      · have hout : ∀ s ∈ J, x ∉ e.cell s := fun s hs hxs => h ⟨s, hs, hxs⟩
        exact (e.sum_cells_of_outside J (fun _ => f) hout).le.trans hx

end Experiment

namespace Density

variable {e : Experiment Ω S} (d : Density e) [MeasurableSingletonClass S]

theorem cell_rpow_le (s : S) (hs : 0 < e.mass s) {u : ℝ} (hu : 1 ≤ u)
    (hi : Integrable (fun x => d.h x ^ u) e.q) :
    e.mass s ^ (2 - u) ≤ ∫ x in e.cell s, d.h x ^ u ∂e.q := by
  have hc : 0 < e.q.real (e.cell s) := by rw [e.mass_cell_q]; exact sq_pos_of_pos hs
  haveI : NeZero (e.q.restrict (e.cell s)) := ⟨by
    intro hz
    rw [measureReal_def, ← Measure.restrict_apply_univ, hz] at hc
    simp at hc⟩
  have ht := (convexOn_rpow hu).map_average_le
    (Real.continuous_rpow_const (zero_le_one.trans hu)).continuousOn isClosed_Ici
    (show ∀ᵐ x ∂e.q.restrict (e.cell s), d.h x ∈ Ici (0 : ℝ) from
      ae_restrict_of_ae d.nonneg)
    d.integrable.integrableOn hi.integrableOn
  rw [setAverage_eq, setAverage_eq, d.cell_integral s, smul_eq_mul,
    smul_eq_mul, e.mass_cell_q, show (e.mass s ^ 2)⁻¹ * e.mass s = (e.mass s)⁻¹ by field_simp,
    Real.inv_rpow hs.le] at ht
  rw [Real.rpow_sub hs, Real.rpow_two, div_eq_mul_inv]
  simpa only [← mul_assoc, mul_inv_cancel₀ (sq_pos_of_pos hs).ne', one_mul] using
    (mul_le_mul_of_nonneg_left ht (sq_nonneg (e.mass s)))

theorem sum_le_moment (J : Finset S) (hJ : ∀ s ∈ J, 0 < e.mass s)
    {u : ℝ} (hu : 1 ≤ u) (hi : Integrable (fun x => d.h x ^ u) e.q) :
    (∑ s ∈ J, e.mass s ^ (2 - u)) ≤ ∫ x, d.h x ^ u ∂e.q := by
  have h0 : ∀ᵐ x ∂e.q, 0 ≤ d.h x ^ u := d.nonneg.mono fun _ hx => Real.rpow_nonneg hx _
  exact (Finset.sum_le_sum fun s hs => d.cell_rpow_le s (hJ s hs) hu hi).trans
    (e.sum_cells_le_integral J hi h0)

end Density

end CommonStates
