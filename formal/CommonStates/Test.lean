import CommonStates.Energy

/-!
# Integrating arbitrary tests of the diagonal

All functions of a finite diagonal are simple. No measurability of the
test function is required. We use this identity under both laws.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
noncomputable section

namespace CommonStates

universe u v

variable {Ω : Type u} {S : Type v} [MeasurableSpace Ω] [MeasurableSpace S]


namespace Experiment

variable (e : Experiment Ω S)

theorem test_expansion (J : Finset S) (F : ℝ → ℝ) (x : Ω) :
    F (e.diagonal J x) = F 0 +
      ∑ s ∈ J, (e.cell s).indicator (fun _ => F ((e.mass s)⁻¹) - F 0) x := by
  by_cases hx : ∃ s ∈ J, x ∈ e.cell s
  · obtain ⟨s, hs, hxs⟩ := hx
    rw [e.diagonal_of_mem J hs hxs,
      e.sum_cells_of_mem J (fun t _ => F ((e.mass t)⁻¹) - F 0) hs hxs]
    ring
  · have hout : ∀ s ∈ J, x ∉ e.cell s := fun s hs hxs => hx ⟨s, hs, hxs⟩
    rw [e.diagonal_of_outside J hout,
      e.sum_cells_of_outside J (fun t _ => F ((e.mass t)⁻¹) - F 0) hout, add_zero]

theorem diagonal_nonneg (J : Finset S) (x : Ω) : 0 ≤ e.diagonal J x := by
  unfold diagonal
  refine Finset.sum_nonneg fun s _ => ?_
  exact Set.indicator_nonneg (fun _ _ => inv_nonneg.mpr (e.mass_nonneg s)) _

variable [MeasurableSingletonClass S]

theorem integrable_test (μ : Measure Ω) [IsFiniteMeasure μ] (J : Finset S) (F : ℝ → ℝ) :
    Integrable (fun x => F (e.diagonal J x)) μ := by
  simp_rw [e.test_expansion]
  exact (integrable_const _).add (integrable_finset_sum J fun s _ =>
    (integrable_const _).indicator (e.measurable_cell s))

theorem integral_test (μ : Measure Ω) [IsProbabilityMeasure μ] (J : Finset S) (F : ℝ → ℝ) :
    (∫ x, F (e.diagonal J x) ∂μ) =
      F 0 + ∑ s ∈ J, μ.real (e.cell s) * (F ((e.mass s)⁻¹) - F 0) := by
  have hi : ∀ s ∈ J, Integrable ((e.cell s).indicator (fun _ => F ((e.mass s)⁻¹) - F 0)) μ :=
    fun s _ => (integrable_const _).indicator (e.measurable_cell s)
  simp_rw [e.test_expansion]
  rw [integral_add (integrable_const _) (integrable_finset_sum J hi), integral_finset_sum J hi,
    integral_const, probReal_univ, one_smul]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [integral_indicator_const _ (e.measurable_cell s), smul_eq_mul]

theorem integral_diagonal_p (J : Finset S) (hJ : ∀ s ∈ J, 0 < e.mass s) :
    (∫ x, e.diagonal J x ∂e.p) = J.card := by
  have ht := e.integral_test e.p J id
  simp only [id_eq, zero_add, sub_zero, e.mass_cell_p] at ht
  rw [ht]
  calc
    _ = ∑ _s ∈ J, (1 : ℝ) := Finset.sum_congr rfl fun s hs => mul_inv_cancel₀ (hJ s hs).ne'
    _ = _ := by simp

theorem integral_diagonal_q (J : Finset S) :
    (∫ x, e.diagonal J x ∂e.q) = ∑ s ∈ J, e.mass s := by
  have ht := e.integral_test e.q J id
  simp only [id_eq, zero_add, sub_zero, e.mass_cell_q] at ht
  rw [ht]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hm : e.mass s = 0
  · simp [hm]
  · field_simp

end Experiment

end CommonStates
