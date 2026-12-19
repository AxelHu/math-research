import ChainDynamics.Stability.Selector

/-! Comparison with any selected chain by the mass off that chain plus
the mean rank distance to it. Choosing an optimal chain gives the sharp
general upper factor 1 + floor(d/2). -/

noncomputable section

namespace AnalyticSpectrum.Uncross

open MeasureTheory Finset Filter

variable {X : Type*} [MeasurableSpace X] (μ : ProbabilityMeasure X)

theorem transport_observable {p : X → X} (hp : Measurable p) {f : X → ℝ} (hf : Test f)
    {g : X → ℝ} (hg : Integrable g (μ : Measure X))
    (h : ∀ x, |f x - f (p x)| ≤ g x) :
    |(∫ x, f x ∂(μ : Measure X)) - (∫ x, f x ∂(μ.map hp.aemeasurable : Measure X))| ≤
      ∫ x, g x ∂(μ : Measure X) := by
  have hi : Integrable f ((μ : Measure X).map p) := hf (μ.map hp.aemeasurable : Measure X)
  have hj : Integrable (fun x => f (p x)) (μ : Measure X) :=
    (integrable_map_measure hi.aestronglyMeasurable hp.aemeasurable).mp hi
  change |(∫ x, f x ∂(μ : Measure X)) - (∫ x, f x ∂(μ : Measure X).map p)| ≤ _
  rw [integral_map hp.aemeasurable hi.aestronglyMeasurable, ← integral_sub (hf _) hj]
  apply abs_integral_le_integral_abs.trans
  exact integral_mono ((hf _).sub hj).abs hg h

namespace Dimension

variable [Lattice X] [OrderTop X] (D : Dimension X) (op : Operations X)
    {t : Finset X} {p : X → X}

theorem nearest_transport (hd : Measurable D.dim) (ho : Ordered (t : Set X))
    (hp : D.Nearest t p) {g : X → ℝ} (hi : Integrable g (μ : Measure X))
    (hg : ∀ x, D.difference x (p x) ≤ g x) :
    tv μ (D.retract op hd μ) ≤ (μ : Measure X).real (t : Set X)ᶜ + ∫ x, g x ∂(μ : Measure X) := by
  haveI := D.measurable_singletons (D.measurable_crossings op hd) hd
  let ξ := μ.map hp.measurable.aemeasurable
  have hfull : (t : Set X) ∈ ae (ξ : Measure X) := by
    change ((μ : Measure X).map p) (t : Set X)ᶜ = 0
    rw [Measure.map_apply hp.measurable t.finite_toSet.measurableSet.compl]
    have hz : p ⁻¹' (t : Set X)ᶜ = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x h => h (hp.mem x)
    rw [hz, measure_empty]
  have htv : tv μ ξ ≤ (μ : Measure X).real (t : Set X)ᶜ := by
    apply tv_le
    intro U hU
    have hu : Test (bit U) := fun _ _ => (integrable_const _).indicator hU
    have ht := t.finite_toSet.measurableSet.compl
    have hb : Integrable (bit (t : Set X)ᶜ) (μ : Measure X) := (integrable_const _).indicator ht
    have he (x : X) : |bit U x - bit U (p x)| ≤ bit (t : Set X)ᶜ x := by
      by_cases hx : x ∈ (t : Set X)ᶜ
      · rw [show bit (t : Set X)ᶜ x = 1 from Set.indicator_of_mem hx _]
        by_cases hxU : x ∈ U <;> by_cases hpU : p x ∈ U <;> simp [bit, hxU, hpU]
      · rw [show bit (t : Set X)ᶜ x = 0 from Set.indicator_of_notMem hx _,
          hp.fixed (not_not.mp hx), sub_self, abs_zero]
    have h := transport_observable μ hp.measurable hu hb he
    rw [bit_mass hU, bit_mass hU, bit_mass ht] at h
    exact h
  have hΔ : D.rankDistance μ ξ ≤ ∫ x, g x ∂(μ : Measure X) := by
    apply D.rankDistance_le
    intro f hf
    exact transport_observable μ hp.measurable hf.test hi
      (fun x => (hf.bound_all x (p x)).trans (hg x))
  apply (tv_triangle μ ξ _).trans
  refine add_le_add htv ?_
  rw [tv_comm]
  have hr := (D.tv_le_rankDistance _ _).trans (D.rankDistance_retract op μ ξ hd)
  rw [D.retract_fixed op ξ hd ho hfull] at hr
  exact hr.trans hΔ

theorem chain_transport (hd : Measurable D.dim) (ho : Ordered (t : Set X)) (ht : t.Nonempty) :
    ∃ p : X → X, D.Nearest t p ∧
      tv μ (D.retract op hd μ) ≤ (μ : Measure X).real (t : Set X)ᶜ +
        ∫ x, D.difference x (p x) ∂(μ : Measure X) := by
  obtain ⟨p, hp⟩ := D.nearest_selector op hd ht
  have hi := bounded_integrable (D.difference_comp op hd hp.measurable)
    (fun x => D.difference_nonneg x (p x)) (fun x => D.difference_le_top x (p x)) (μ : Measure X)
  exact ⟨p, hp, D.nearest_transport μ op hd ho hp hi (fun _ => le_rfl)⟩

theorem comparison_chain (hd : Measurable D.dim) (ho : Ordered (t : Set X)) :
    tv μ (D.retract op hd μ) ≤ (1 + ((D.dim ⊤ / 2 : ℕ) : ℝ)) *
      (μ : Measure X).real (t : Set X)ᶜ := by
  classical
  haveI := D.measurable_singletons (D.measurable_crossings op hd) hd
  obtain ⟨a, ha⟩ := D.bottom_exists
  let S := insert a (insert ⊤ t)
  have hS : Ordered (S : Set X) := by
    intro x hx y hy
    simp only [S, mem_coe, mem_insert] at hx hy
    rcases hx with rfl | rfl | hx
    · exact Or.inl (ha y)
    · exact Or.inr le_top
    rcases hy with rfl | rfl | hy
    · exact Or.inr (ha x)
    · exact Or.inl le_top
    exact ho x hx y hy
  have hat : a ∈ S := mem_insert_self _ _
  have htt : ⊤ ∈ S := mem_insert_of_mem (mem_insert_self _ _)
  obtain ⟨p, hp⟩ := D.nearest_selector op hd ⟨a, hat⟩
  let c := ((D.dim ⊤ / 2 : ℕ) : ℝ)
  let g := (S : Set X)ᶜ.indicator (fun _ => c)
  have hm := S.finite_toSet.measurableSet.compl
  have hi : Integrable g (μ : Measure X) := (integrable_const _).indicator hm
  have hg (x : X) : D.difference x (p x) ≤ g x := by
    by_cases hx : x ∈ (S : Set X)ᶜ
    · unfold g
      rw [Set.indicator_of_mem hx]
      exact hp.endpoint_bound ha hat htt x
    · unfold g
      rw [Set.indicator_of_notMem hx, hp.fixed (not_not.mp hx), D.difference_self]
  have h := D.nearest_transport μ op hd hS hp hi hg
  unfold g at h
  rw [integral_indicator hm, setIntegral_const, smul_eq_mul] at h
  have hsub : (S : Set X)ᶜ ⊆ (t : Set X)ᶜ := fun _ hx hy =>
    hx (mem_insert_of_mem (mem_insert_of_mem hy))
  have hu := measureReal_mono (μ := (μ : Measure X)) hsub
  change _ ≤ (1 + c) * _
  apply h.trans
  calc
    _ = (1 + c) * (μ : Measure X).real (S : Set X)ᶜ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hu (by unfold c; positivity)

theorem optimal_comparison (hd : Measurable D.dim) :
    ∃ (t : Finset X) (ξ : ProbabilityMeasure X),
      Ordered (t : Set X) ∧ (t : Set X) ∈ ae (ξ : Measure X) ∧
      tv μ ξ = (μ : Measure X).real (t : Set X)ᶜ ∧
      (∀ (u : Finset X) (ζ : ProbabilityMeasure X), Ordered (u : Set X) →
        (u : Set X) ∈ ae (ζ : Measure X) → tv μ ξ ≤ tv μ ζ) ∧
      tv μ ξ ≤ tv μ (D.retract op hd μ) ∧
      tv μ (D.retract op hd μ) ≤ (1 + ((D.dim ⊤ / 2 : ℕ) : ℝ)) * tv μ ξ := by
  obtain ⟨t, ξ, ht, hξ, he, hmin, _, _⟩ := D.nearest_tv op μ hd
  obtain ⟨s, h, _⟩ := D.retract_limit op μ hd
  refine ⟨t, ξ, ht, hξ, he, hmin, hmin s _ h.ordered h.full, ?_⟩
  rw [he]
  exact D.comparison_chain μ op hd ht

end Dimension

end AnalyticSpectrum.Uncross
