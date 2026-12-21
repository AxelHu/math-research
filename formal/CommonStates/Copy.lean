import CommonStates.Split

/-!
# Concrete sharp examples with arbitrary finite state weights

A sample of the common state is copied twice under the joint law.
Under the independent law the two entries are fresh samples. The joint
law, product law, conditional identity and density are all constructed.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
noncomputable section

namespace CommonStates

universe v

namespace Copy

variable {S : Type v} [MeasurableSpace S] [MeasurableEq S]
variable (π : Measure S) [IsProbabilityMeasure π]

omit [MeasurableEq S] in
private theorem measurable_pair : Measurable (fun t : S => (t, t)) :=
  measurable_id.prodMk measurable_id

def experiment : Experiment (S × S) S where
  p := π.map fun s => (s, s)
  q := π.prod π
  probP := Measure.isProbabilityMeasure_map measurable_pair.aemeasurable
  probQ := inferInstanceAs (IsProbabilityMeasure (π.prod π))
  left := Prod.fst
  right := Prod.snd
  mLeft := measurable_fst
  mRight := measurable_snd
  agree := by
    apply (ae_map_iff measurable_pair.aemeasurable
      (measurableSet_eq_fun measurable_fst measurable_snd)).mpr
    exact Eventually.of_forall fun _ => rfl
  independent := by
    apply (indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      measurable_snd.aemeasurable).mpr
    rw [Measure.map_fst_prod, Measure.map_snd_prod, measure_univ, one_smul]
    exact Measure.map_id'
  sameLeft := by
    intro s
    rw [measureReal_def, measureReal_def, ← Measure.map_apply measurable_fst (measurableSet_singleton s),
      Measure.map_fst_prod, measure_univ, one_smul,
      Measure.map_apply measurable_pair (measurable_fst (measurableSet_singleton s))]
    rfl
  sameRight := by
    intro s
    rw [measureReal_def, measureReal_def, ← Measure.map_apply measurable_snd (measurableSet_singleton s),
      Measure.map_snd_prod, measure_univ, one_smul,
      Measure.map_apply measurable_pair (measurable_fst (measurableSet_singleton s))]
    rfl

theorem mass (s : S) : (experiment π).mass s = π.real {s} := by
  change (π.map (fun t => (t, t))).real (Prod.fst ⁻¹' {s}) = _
  rw [measureReal_def, Measure.map_apply measurable_pair
    (measurable_fst (measurableSet_singleton s))]
  rfl

theorem conditional (s : S) : (experiment π).sameConditional s := by
  intro A _
  have hsingle : ∀ x ∈ (experiment π).cell s, x = (s, s) :=
    fun x hx => Prod.ext ((experiment π).mem_cell.mp hx).1 ((experiment π).mem_cell.mp hx).2
  by_cases hs : (s, s) ∈ A
  · have hc : (experiment π).cell s ⊆ A := fun x hx => (hsingle x hx).symm ▸ hs
    rw [Set.inter_eq_right.mpr hc, (experiment π).mass_cell_q, (experiment π).mass_cell_p, sq]
  · have hempty : A ∩ (experiment π).cell s = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro x hx
      exact hs ((hsingle x hx.2) ▸ hx.1)
    simp [hempty]

variable [Fintype S] (hπ : ∀ s : S, 0 < π.real {s})

include hπ in
theorem all_positive : ∀ s ∈ (Finset.univ : Finset S), 0 < (experiment π).mass s :=
  fun s _ => (mass π s).symm ▸ hπ s

def density (hπ : ∀ s : S, 0 < π.real {s}) : Density (experiment π) :=
  (experiment π).splitDensity Finset.univ
    (Eventually.of_forall fun _ => Finset.mem_univ _) (all_positive π hπ) (fun s _ => conditional π s)

theorem exact_energy : (density π hπ).energy = Fintype.card S := by
  simpa only [Finset.card_univ] using (experiment π).split_energy Finset.univ
    (Eventually.of_forall fun _ => Finset.mem_univ _) (all_positive π hπ) (fun s _ => conditional π s)

theorem exact_moment {u : ℝ} (hu : 0 < u) :
    (∫ x, (density π hπ).h x ^ u ∂π.prod π) = ∑ s : S, π.real {s} ^ (2 - u) := by
  simpa only [mass] using (experiment π).integral_rpow_q Finset.univ (all_positive π hπ) hu

theorem exact_centered (u : ℝ) :
    (∫ x, |(density π hπ).h x - 1| ^ u ∂π.prod π) =
      1 - (∑ s : S, π.real {s} ^ 2) + ∑ s : S, π.real {s} ^ 2 * |(π.real {s})⁻¹ - 1| ^ u := by
  simpa only [mass] using (experiment π).integral_centered_q Finset.univ u

theorem exact_log :
    (∫ x, (density π hπ).h x * Real.log ((density π hπ).h x) ∂π.prod π) =
      ∑ s : S, π.real {s} * Real.log ((π.real {s})⁻¹) := by
  simpa only [mass] using (experiment π).integral_log_q Finset.univ

end Copy

end CommonStates
