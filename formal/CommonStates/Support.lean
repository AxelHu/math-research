import CommonStates.Law
import CommonStates.Test

/-!
# Exhaustion of the joint law

The product formula excludes a diffuse component on the diagonal under
one-way absolute continuity. This step requires measurable equality of
state values, as holds in every standard Borel state space.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
noncomputable section

namespace CommonStates

universe u v

variable {Ω : Type u} {S : Type v} [MeasurableSpace Ω] [MeasurableSpace S]


namespace Experiment

variable (e : Experiment Ω S)

theorem countable_positive [MeasurableSingletonClass S] : e.positive.Countable := by
  refine (Measure.countable_meas_level_set_pos (μ := e.p) e.mLeft).mono ?_
  intro s hs
  change 0 < e.p (e.left ⁻¹' {s})
  apply pos_iff_ne_zero.mpr
  intro hz
  exact (show 0 < e.mass s from hs).ne' ((measureReal_eq_zero_iff (measure_ne_top e.p _)).mpr hz)

theorem split_by_cells [MeasurableSingletonClass S] (J : Finset S) (hcover : ∀ᵐ x ∂e.p, e.left x ∈ J) (A : Set Ω) :
    ∑ s ∈ J, e.p.real (A ∩ e.cell s) = e.p.real A := by
  let g (s : S) := (e.cell s).indicator (fun _ => (1 : ℝ))
  have hi : ∀ s ∈ J, Integrable (g s) (e.p.restrict A) :=
    fun s _ => (integrable_const _).indicator (e.measurable_cell s)
  have hone : (fun x => ∑ s ∈ J, g s x) =ᵐ[e.p.restrict A] fun _ => (1 : ℝ) := by
    refine ae_restrict_of_ae ?_
    filter_upwards [e.agree, hcover] with x hx hs
    exact e.sum_cells_of_mem J (fun _ _ => 1) hs (e.mem_cell.mpr ⟨rfl, hx.symm⟩)
  have hh := integral_congr_ae hone
  rw [integral_finset_sum J hi, setIntegral_const, smul_eq_mul, mul_one] at hh
  refine Eq.trans (Finset.sum_congr rfl fun s _ => ?_) hh
  unfold g
  rw [setIntegral_indicator (e.measurable_cell s), setIntegral_const, smul_eq_mul, mul_one]

variable [MeasurableEq S]

theorem null_diffuse_diagonal :
    e.q {x | e.left x = e.right x ∧ e.left x ∉ e.positive} = 0 := by
  let B : Set (S × S) := {z | z.1 = z.2 ∧ z.1 ∉ e.positive}
  have hm : MeasurableSet B :=
    (measurableSet_eq_fun measurable_fst measurable_snd).inter
      (measurable_fst e.countable_positive.measurableSet.compl)
  have prodEq := (indepFun_iff_map_prod_eq_prod_map_map e.mLeft.aemeasurable
    e.mRight.aemeasurable).mp e.independent
  change e.q ((fun x => (e.left x, e.right x)) ⁻¹' B) = 0
  rw [← Measure.map_apply (e.mLeft.prodMk e.mRight) hm, prodEq, Measure.prod_apply hm]
  have hzero (s : S) : e.q.map e.right (Prod.mk s ⁻¹' B) = 0 := by
    rw [Measure.map_apply e.mRight (measurable_prodMk_left hm)]
    by_cases hs : s ∈ e.positive
    · have h_empty : e.right ⁻¹' (Prod.mk s ⁻¹' B) = ∅ := by
        ext x
        exact iff_of_false (fun h => h.2 hs) (Set.notMem_empty _)
      rw [h_empty, measure_empty]
    · have hz : e.mass s = 0 :=
        le_antisymm (le_of_not_gt hs) (e.mass_nonneg s)
      have hr : e.q (e.right ⁻¹' {s}) = 0 := by
        rw [← measureReal_eq_zero_iff, e.sameRight]
        exact hz
      exact measure_mono_null (fun _ h => h.1.symm) hr
  simp only [hzero, lintegral_zero]

theorem ae_positive (hp : e.p ≪ e.q) : ∀ᵐ x ∂e.p, e.left x ∈ e.positive := by
  have hd : ∀ᵐ x ∂e.p, ¬ (e.left x = e.right x ∧ e.left x ∉ e.positive) := by
    rw [ae_iff]
    simp only [not_not]
    exact hp e.null_diffuse_diagonal
  filter_upwards [e.agree, hd] with x hx hdx
  exact by_contradiction fun h => hdx ⟨hx, h⟩

theorem sum_mass_eq_one (hp : e.p ≪ e.q) (J : Finset S) (hJ : (J : Set S) = e.positive) :
    ∑ s ∈ J, e.mass s = 1 := by
  have hcover : ∀ᵐ x ∂e.p, e.left x ∈ J := by
    filter_upwards [e.ae_positive hp] with x hx
    exact show e.left x ∈ (J : Set S) by rw [hJ]; exact hx
  simpa only [Set.univ_inter, e.mass_cell_p, probReal_univ] using e.split_by_cells J hcover univ

end Experiment

end CommonStates
