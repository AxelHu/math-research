import ChainOptima.Mixture

/-! The distance to a chain on every finitely generated cone of finite
measures is a minimum of finitely many fixed linear forms. The same
finite set of chains recovers every optimizer after deleting null points. -/

noncomputable section
namespace ChainOptima

open SharpChain

open MeasureTheory SharpChain.Sample
open scoped Classical NNReal

variable {α ι : Type*} [Fintype ι] [MeasurableSpace α] [PartialOrder α]
    [MeasurableSingletonClass α] (μ : ι → Measure α) [∀ i, IsFiniteMeasure (μ i)]
    {n : ℕ}

theorem chain_distance_fan (hn : ∀ T : Finset α, LinearSet T → T.card ≤ n) :
    ∃ G : Finset (Finset α), (∀ T ∈ G, LinearSet T) ∧
      ∀ a : ι → ℝ≥0,
        IsLeast ((fun T : Finset α => ∑ i, (a i:ℝ) * (μ i).real (T : Set α)ᶜ) '' (G : Set _))
          (chainDistance (∑ i, a i • μ i)) ∧
        ∀ U, BestChain (∑ i, a i • μ i) U →
          positiveCore (atom (∑ i, a i • μ i)) U ∈ G := by
  obtain ⟨F,hF⟩ := mixture_points μ hn
  refine ⟨coreCandidates F,fun _ hT => (mem_coreCandidates.mp hT).1,?_⟩
  intro a
  obtain ⟨T,hT,ht⟩ := mixture_candidate μ hn a (hF a)
  refine ⟨⟨⟨T,hT,?_⟩,?_⟩,?_⟩
  · exact (mixture_real μ a (T : Set α)ᶜ).symm.trans ht.2
  · rintro _ ⟨U,hU,rfl⟩
    exact (distance_le _ _ (mem_coreCandidates.mp hU).1).trans_eq (mixture_real μ a (U : Set α)ᶜ)
  intro U hU
  exact mem_coreCandidates.mpr ⟨(positiveCore_mem hU.1).1,hF a U hU⟩

end ChainOptima
