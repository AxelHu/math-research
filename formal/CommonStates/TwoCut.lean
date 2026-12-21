import CommonStates.Mismatch

/-!
# Charging the part of the weak budget already used up at height one
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
noncomputable section

namespace CommonStates

universe u v

variable {Ω : Type u} {S : Type v} [MeasurableSpace Ω] [MeasurableSpace S]

variable {μ : Measure Ω} [IsFiniteMeasure μ]

theorem integral_le_two_cutoffs {f : Ω → ℝ} (hf : Integrable f μ) (h0 : 0 ≤ᵐ[μ] f)
    {E : Set Ω} (hE : MeasurableSet E) {C R : ℝ} (hR : 1 ≤ R)
    (ht : ∀ t > R, t ^ 2 * μ.real {x | t < f x} ≤ C) :
    (∫ x in E, f x ∂μ) ≤ μ.real E +
      (R - 1) * (μ.restrict E).real {x | 1 ≤ f x} + C / R := by
  let A := {x | 1 ≤ f x}
  let B := E ∩ toMeasurable μ (A ∩ E)
  have hB : MeasurableSet B := hE.inter (measurableSet_toMeasurable _ _)
  have hsub : B ⊆ E := inter_subset_left
  have hsize : μ.real B ≤ (μ.restrict E).real A := by
    rw [measureReal_restrict_apply' hE]
    calc
      _ ≤ μ.real (toMeasurable μ (A ∩ E)) := measureReal_mono inter_subset_right
      _ = _ := by rw [measureReal_def, measure_toMeasurable, measureReal_def]
  have hsmall : (∫ x in E \ B, f x ∂μ) ≤ μ.real E - μ.real B := by
    calc
      _ ≤ ∫ _x in E \ B, (1 : ℝ) ∂μ := by
        apply setIntegral_mono_on hf.integrableOn (integrable_const _) (hE.diff hB)
        intro x hx
        apply le_of_not_ge
        intro hx'
        exact hx.2 ⟨hx.1, subset_toMeasurable μ _ ⟨hx', hx.1⟩⟩
      _ = _ := by rw [setIntegral_const, smul_eq_mul, mul_one, measureReal_diff hsub hB]
  have hbig := integral_le_cutoff_of_tail hf h0 B (zero_lt_one.trans_le hR) ht
  have hsum := setIntegral_union (μ := μ) (f := f)
    (show Disjoint (E \ B) B from disjoint_sdiff_left) hB hf.integrableOn hf.integrableOn
  have hcancel : (E \ B) ∪ B = E := by
    ext x
    by_cases hx : x ∈ B
    · simp [hx, hsub hx]
    · simp [hx]
  rw [hcancel] at hsum
  rw [hsum]
  have hcost := mul_le_mul_of_nonneg_left hsize (sub_nonneg.mpr hR)
  change _ ≤ μ.real E + (R - 1) * (μ.restrict E).real A + C / R
  linarith

namespace Density

variable {e : Experiment Ω S} (d : Density e) [MeasurableSingletonClass S]

theorem centered_two_cutoffs {C : ℝ} (h : d.CenteredTail C) (s : S)
    {R : ℝ} (hR : 1 ≤ R) :
    e.mass s - e.mass s ^ 2 ≤ e.mass s ^ 2 +
      (R - 1) * (C - 2 * e.mass s * (1 - e.mass s)) + C / R := by
  have hi : Integrable (fun x => |d.h x - 1|) e.q :=
    (d.integrable.sub (integrable_const _)).abs
  have hb := integral_le_two_cutoffs hi
    (Eventually.of_forall (fun x => abs_nonneg _)) (e.measurable_cell s)
    hR (fun t htt => h t ((zero_lt_one.trans_le hR).trans htt))
  rw [e.mass_cell_q] at hb
  refine ((d.centered_deficit s).trans hb).trans ?_
  exact add_le_add_left
    (add_le_add_right (mul_le_mul_of_nonneg_left
      (le_sub_iff_add_le.mpr (d.tail_budget h s)) (sub_nonneg.mpr hR)) _) _

end Density

end CommonStates
