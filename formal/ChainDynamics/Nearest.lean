import ChainDynamics.Distance

/-! The optimal mass off a chain is exactly the optimal total variation
distance to a law carried by a finite chain. The two inequalities below
compare this distance to the probability of an incomparable pair. -/

noncomputable section

namespace AnalyticSpectrum.Uncross

open MeasureTheory Finset

variable {X : Type*} [Lattice X] [MeasurableSpace X] [OrderTop X]
    (μ : ProbabilityMeasure X)

theorem push_to_chain [MeasurableSingletonClass X] {t : Finset X} (ht : ⊤ ∈ t) :
    ∃ ν : ProbabilityMeasure X, (t : Set X) ∈ ae (ν : Measure X) ∧
      ∀ U : Set X, MeasurableSet U →
      |(μ : Measure X).real U - (ν : Measure X).real U| ≤ (μ : Measure X).real (t : Set X)ᶜ := by
  classical
  let p : X → X := (t : Set X).piecewise id (fun _ => ⊤)
  have hp : Measurable p := measurable_id.piecewise t.finite_toSet.measurableSet measurable_const
  have he (x : X) (hx : x ∈ t) : p x = x := by
    have hx' : x ∈ (t : Set X) := hx
    simp only [p, Set.piecewise, if_pos hx', id_eq]
  have hf (x : X) : p x ∈ t := by
    by_cases hx : x ∈ t
    · rw [he x hx]
      exact hx
    · have hx' : x ∉ (t : Set X) := hx
      simpa only [p, Set.piecewise, if_neg hx'] using ht
  refine ⟨μ.map hp.aemeasurable, ?_, ?_⟩
  · change ((μ : Measure X).map p) (t : Set X)ᶜ = 0
    rw [Measure.map_apply hp t.finite_toSet.measurableSet.compl]
    have hz : p ⁻¹' (t : Set X)ᶜ = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x h => h (hf x)
    rw [hz, measure_empty]
  intro U hU
  change |(μ : Measure X).real U - ((μ : Measure X).map p).real U| ≤ _
  have hm : ((μ : Measure X).map p).real U = (μ : Measure X).real (p ⁻¹' U) := by
    rw [measureReal_def, Measure.map_apply hp hU]
    rfl
  rw [hm, abs_le]
  have h₁ : U ⊆ (p ⁻¹' U) ∪ (t : Set X)ᶜ := by
    intro x hx
    by_cases h : x ∈ t
    · exact Or.inl (show p x ∈ U from (he _ h).symm ▸ hx)
    · exact Or.inr h
  have h₂ : (p ⁻¹' U) ⊆ U ∪ (t : Set X)ᶜ := by
    intro x hx
    by_cases h : x ∈ t
    · exact Or.inl ((he _ h) ▸ (show p x ∈ U from hx))
    · exact Or.inr h
  have h₃ := (measureReal_mono (μ := (μ : Measure X)) h₁).trans (measureReal_union_le _ _)
  have h₄ := (measureReal_mono (μ := (μ : Measure X)) h₂).trans (measureReal_union_le _ _)
  constructor <;> linarith

omit [OrderTop X] in
theorem pair_lower_bound [MeasurableSingletonClass X] (hm : MeasurableSet (crossings X))
    {t : Finset X} (ho : Ordered (t : Set X)) :
    ((μ : Measure X).prod (μ : Measure X)).real (crossings X) ≤
      1 - (1 - (μ : Measure X).real (t : Set X)ᶜ) ^ 2 := by
  let ρ := (μ : Measure X).prod (μ : Measure X)
  have h : (t : Set X) ×ˢ (t : Set X) ⊆ (crossings X)ᶜ :=
    fun z hz hh => hh (ho z.1 hz.1 z.2 hz.2)
  have h₁ := measureReal_mono (μ := ρ) h
  have h₂ : ρ.real ((t : Set X) ×ˢ (t : Set X)) = ((μ : Measure X).real (t : Set X)) ^ 2 := by
    unfold ρ
    rw [measureReal_def, measureReal_def, pow_two, Measure.prod_prod, ENNReal.toReal_mul]
  rw [h₂, measureReal_compl hm] at h₁
  rw [measureReal_compl t.finite_toSet.measurableSet]
  have hr : ρ.real Set.univ = 1 := by simp [ρ]
  have hu : (μ : Measure X).real Set.univ = 1 := by simp
  rw [hu, sub_sub_cancel]
  change ρ.real (crossings X) ≤ _
  linarith

theorem Dimension.nearest_chain (D : Dimension X) (op : Operations X) (hd : Measurable D.dim) :
    ∃ (t : Finset X) (ν : ProbabilityMeasure X),
      Ordered (t : Set X) ∧ (t : Set X) ∈ ae (ν : Measure X) ∧
      (∀ U : Set X, MeasurableSet U →
        |(μ : Measure X).real U - (ν : Measure X).real U| ≤ (μ : Measure X).real (t : Set X)ᶜ) ∧
      (∀ (u : Finset X) (ξ : ProbabilityMeasure X), Ordered (u : Set X) →
        (u : Set X) ∈ ae (ξ : Measure X) →
        ∃ U : Set X, MeasurableSet U ∧
          (μ : Measure X).real (t : Set X)ᶜ ≤ |(μ : Measure X).real U - (ξ : Measure X).real U|) ∧
      ((μ : Measure X).prod (μ : Measure X)).real (crossings X) ≤
        1 - (1 - (μ : Measure X).real (t : Set X)ᶜ) ^ 2 ∧
      ((μ : Measure X).real (t : Set X)ᶜ) ^ 2 ≤
        ((D.dim ⊤ - 1 : ℕ) : ℝ) * ((μ : Measure X).prod (μ : Measure X)).real (crossings X) := by
  classical
  have hm := D.measurable_crossings op hd
  haveI := D.measurable_singletons hm hd
  let F := range (D.dim ⊤ + 1)
  have hF : ∀ x ∈ (Set.univ : Set X), D.dim x ∈ F :=
    fun _ _ => mem_range.mpr (Nat.lt_succ_of_le (D.strict.monotone le_top))
  obtain ⟨s, _, ho, hmax⟩ := D.maximum_chain μ F.card F le_rfl _ hF
  let t := insert (⊤ : X) s
  have ht : Ordered (t : Set X) := by
    intro x hx y hy
    rcases mem_insert.mp hx with he | hsx
    · subst x
      exact Or.inr le_top
    rcases mem_insert.mp hy with he | hsy
    · subst y
      exact Or.inl le_top
    exact ho x hsx y hsy
  have hbest (u : Finset X) (hu : Ordered (u : Set X)) :
      (μ : Measure X).real (t : Set X)ᶜ ≤ (μ : Measure X).real (u : Set X)ᶜ := by
    rw [measureReal_compl t.finite_toSet.measurableSet, measureReal_compl u.finite_toSet.measurableSet]
    apply sub_le_sub_left
    exact (hmax u (Set.subset_univ _) hu).trans
      (measureReal_mono (fun _ hx => mem_insert_of_mem hx))
  obtain ⟨ν, hν, he⟩ := push_to_chain μ (t := t) (mem_insert_self _ _)
  refine ⟨t, ν, ht, hν, he, ?_, pair_lower_bound μ hm ht, ?_⟩
  · intro u ξ hu hξ
    refine ⟨(u : Set X)ᶜ, u.finite_toSet.measurableSet.compl, ?_⟩
    have hz : (ξ : Measure X) (u : Set X)ᶜ = 0 := hξ
    have hz' : (ξ : Measure X).real (u : Set X)ᶜ = 0 := by rw [measureReal_def, hz]; simp
    rw [hz', sub_zero]
    exact (hbest u hu).trans (le_abs_self _)
  · obtain ⟨u, hu, hb⟩ := D.chain_distance μ op hd
    exact (pow_le_pow_left₀ ENNReal.toReal_nonneg (hbest u hu) 2).trans hb

end AnalyticSpectrum.Uncross
