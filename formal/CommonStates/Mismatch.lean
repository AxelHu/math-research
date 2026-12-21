import CommonStates.Centered

/-!
# A simultaneous bound on the mismatch and a diagonal tail

The sets of mismatches are measurable even when equality of arbitrary
state values is not assumed measurable. We only test membership in the
fixed singleton.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
noncomputable section

namespace CommonStates

universe u v

variable {Ω : Type u} {S : Type v} [MeasurableSpace Ω] [MeasurableSpace S]

namespace Density

variable {e : Experiment Ω S} (d : Density e)

theorem centered_at_one {C : ℝ} (h : d.CenteredTail C) :
    e.q.real {x | 1 ≤ |d.h x - 1|} ≤ C := by
  let A := {x | 1 ≤ |d.h x - 1|}
  have ht : Tendsto (fun t : ℝ => t ^ 2 * e.q.real A) (nhdsWithin 1 (Iio 1))
      (nhds (e.q.real A)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    simpa using ((tendsto_id (α := ℝ) (x := nhds 1)).pow 2).mul_const (e.q.real A)
  apply le_of_tendsto ht
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with t htt
  apply le_trans _ (h t htt.1)
  exact mul_le_mul_of_nonneg_left
    (measureReal_mono fun _ hx => htt.2.trans_le hx) (sq_nonneg t)

theorem vanishes_on_null {A : Set Ω} (hA : MeasurableSet A) (hp : e.p.real A = 0) :
    ∀ᵐ x ∂e.q, x ∈ A → d.h x = 0 := by
  rw [← ae_restrict_iff' hA]
  have hi : Integrable d.h (e.q.restrict A) := d.integrable.integrableOn
  exact (integral_eq_zero_iff_of_nonneg_ae (ae_restrict_of_ae d.nonneg) hi).mp
    ((d.represent A hA).trans hp)

end Density

namespace Experiment

variable (e : Experiment Ω S)

def mismatch (s : S) : Set Ω :=
  ((e.left ⁻¹' {s}) \ e.cell s) ∪ ((e.right ⁻¹' {s}) \ e.cell s)

theorem mismatch_disjoint (s : S) : Disjoint (e.cell s) (e.mismatch s) := by
  apply Set.disjoint_left.mpr
  rintro x hx (hl|hr)
  · exact hl.2 hx
  · exact hr.2 hx

theorem mismatch_null (s : S) : e.p.real (e.mismatch s) = 0 := by
  have he : e.mismatch s =ᵐ[e.p] (∅ : Set Ω) := by
    filter_upwards [e.agree] with x hx
    change (x ∈ e.mismatch s) = (x ∈ (∅ : Set Ω))
    simp [mismatch, cell, hx]
  rw [measureReal_congr he, measureReal_empty]

variable [MeasurableSingletonClass S]

theorem measurable_mismatch (s : S) : MeasurableSet (e.mismatch s) :=
  ((e.mLeft (measurableSet_singleton s)).diff (e.measurable_cell s)).union
    ((e.mRight (measurableSet_singleton s)).diff (e.measurable_cell s))

theorem mismatch_mass (s : S) :
    e.q.real (e.mismatch s) = 2 * e.mass s * (1 - e.mass s) := by
  have hd : Disjoint ((e.left ⁻¹' {s}) \ e.cell s) ((e.right ⁻¹' {s}) \ e.cell s) :=
    Set.disjoint_left.mpr fun _ hl hr => hl.2 ⟨hl.1, hr.1⟩
  unfold mismatch
  rw [measureReal_union hd
    ((e.mRight (measurableSet_singleton s)).diff (e.measurable_cell s)),
    measureReal_diff (show e.cell s ⊆ e.left ⁻¹' {s} from inter_subset_left)
      (e.measurable_cell s),
    measureReal_diff (show e.cell s ⊆ e.right ⁻¹' {s} from inter_subset_right)
      (e.measurable_cell s), e.mass_cell_q, e.sameLeft, e.sameRight]
  unfold mass
  ring

end Experiment

namespace Density

variable {e : Experiment Ω S} (d : Density e) [MeasurableSingletonClass S]

theorem tail_budget {C : ℝ} (h : d.CenteredTail C) (s : S) :
    (e.q.restrict (e.cell s)).real {x | 1 ≤ |d.h x - 1|} +
      2 * e.mass s * (1 - e.mass s) ≤ C := by
  let A := {x | 1 ≤ |d.h x - 1|}
  have he : ((A ∩ e.cell s) ∪ e.mismatch s : Set Ω) =ᵐ[e.q]
      ((A ∩ e.cell s) ∪ (e.mismatch s ∩ A) : Set Ω) := by
    filter_upwards [d.vanishes_on_null (e.measurable_mismatch s) (e.mismatch_null s)]
      with x hx
    apply propext
    change x ∈ (A ∩ e.cell s) ∪ e.mismatch s ↔ x ∈ (A ∩ e.cell s) ∪ (e.mismatch s ∩ A)
    simp only [mem_union, mem_inter_iff, A, mem_setOf_eq]
    by_cases hm : x ∈ e.mismatch s
    · simp [hm, hx hm]
    · simp [hm]
  have hd : Disjoint (A ∩ e.cell s) (e.mismatch s) :=
    (e.mismatch_disjoint s).mono_left inter_subset_right
  rw [measureReal_restrict_apply' (e.measurable_cell s), ← e.mismatch_mass,
    ← measureReal_union hd (e.measurable_mismatch s), measureReal_congr he]
  exact (measureReal_mono (union_subset inter_subset_left inter_subset_right)).trans
    (d.centered_at_one h)

end Density

end CommonStates
