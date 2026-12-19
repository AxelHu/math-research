import ProductFibres.InvariantSupport

/-! The finite alphabets give uniform contraction bounds on all arms
and compact concentration of their product. -/
noncomputable section
namespace ProductFibres.Stop
open MeasureTheory Function Metric Set Filter Topology
open scoped ENNReal

variable {I : Type*} [Fintype I] {J : I → Type*} [∀ i, Fintype (J i)]

theorem contractions (c : ∀ i, J i → ℝ) (hc : ∀ i a, 0 < c i a) (hc' : ∀ i a, c i a < 1) :
    ∃ d R : ℝ, 0 < d ∧ d ≤ 1 ∧ 0 ≤ R ∧ R < 1 ∧
      (∀ i a, d ≤ c i a) ∧ ∀ i a, c i a ≤ R := by
  classical
  by_cases he : (Finset.univ : Finset (Σ i, J i)).Nonempty
  · let f (w : Σ i, J i) := c w.1 w.2
    obtain ⟨u,_,hu⟩ := Finset.exists_min_image _ f he
    obtain ⟨v,_,hv⟩ := Finset.exists_max_image _ f he
    exact ⟨f u,f v,hc _ _,(hc' _ _).le,(hc _ _).le,hc' _ _,
      fun i a => hu ⟨i,a⟩ (Finset.mem_univ _),fun i a => hv ⟨i,a⟩ (Finset.mem_univ _)⟩
  · have hf (i : I) (a : J i) : False := he ⟨⟨i,a⟩,Finset.mem_univ _⟩
    exact ⟨1,0,zero_lt_one,le_rfl,le_rfl,zero_lt_one,
      fun i a => (hf i a).elim,fun i a => (hf i a).elim⟩

variable {X : I → Type*} [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℝ (X i)]
  [∀ i, FiniteDimensional ℝ (X i)] [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]

theorem compact_support (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    (p : ∀ i, J i → ℝ≥0∞) (A : ∀ i, J i → X i ≃L[ℝ] X i)
    (b : ∀ i, J i → X i)
    (hs : ∀ i, μ i = ∑ a, p i a • (μ i).map (fun z => b i a + A i a z))
    (c : ∀ i, J i → ℝ) (hA : ∀ i a x, ‖A i a x‖ = c i a * ‖x‖)
    {R : ℝ} (hR : 0 ≤ R) (hR' : R < 1) (hc : ∀ i a, c i a ≤ R) :
    ∃ K, IsCompact K ∧ ∀ᵐ x ∂Measure.pi μ, x ∈ K := by
  have h (i : I) : ∃ M : ℝ, ∀ᵐ x ∂μ i, x ∈ closedBall (0 : X i) M := by
    apply bounded_law (B:=∑ a, ‖b i a‖) (p i) (fun a x => b i a + A i a x)
      (fun a => (continuous_const.add (A i a).continuous).measurable) (hs i) hR hR'
    intro a x
    refine (norm_add_le ..).trans (add_le_add ?_ ?_)
    · exact Finset.single_le_sum (f:=fun a => ‖b i a‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_univ a)
    · rw [hA]
      exact mul_le_mul_of_nonneg_right (hc i a) (norm_nonneg _)
  choose M hM using h
  refine ⟨univ.pi fun i => closedBall (0 : X i) (M i),
    isCompact_univ_pi fun i => isCompact_closedBall _ _,?_⟩
  simp only [mem_univ_pi,ae_all_iff]
  intro i
  have hv := measurePreserving_eval μ i
  apply ae_of_ae_map hv.measurable.aemeasurable
  rw [hv.map_eq]
  exact hM i

end ProductFibres.Stop
