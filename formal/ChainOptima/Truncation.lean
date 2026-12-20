import ChainOptima.Transfer
import ChainOptima.ChainFan

/-! Finite determination for every finite measure whose point masses
belong to a fixed finite-dimensional real span. -/

noncomputable section
namespace ChainOptima

open SharpChain MeasureTheory SharpChain.Sample
open scoped Classical

variable {α ι : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] [PartialOrder α]
    [Fintype ι] (μ : ι → Measure α) [∀ i, IsFiniteMeasure (μ i)] {L : ℝ}

/-- The same finite set works for all coefficients, including cancellation.
The atomless parts of the measures being optimized are unrestricted. -/
theorem real_span_truncation (h : ∀ i, ChainFiniteOn (atoms (μ i))) (hL : 1 < L) :
    ∃ F : Finset α, ∀ ν : Measure α, IsFiniteMeasure ν → InAtomSpan μ ν →
      (∃ T ⊆ F, BestChain ν T) ∧ (∃ e, DistanceGap ν e) ∧
      (∀ U, BestChain ν U → positiveCore (atom ν) U ⊆ F) ∧
      ∀ U : Finset α, LinearSet U →
        chainDistance ν + (L-1) * ν.real ((U \ F : Finset α) : Set α) ≤ ν.real (U : Set α)ᶜ ∧
        (L-1) * (ν.real ((U ∩ F : Finset α) : Set α)ᶜ - chainDistance ν) ≤
          L * (ν.real (U : Set α)ᶜ - chainDistance ν) := by
  obtain ⟨F,hF⟩ := capture_span μ h hL.le
  refine ⟨F,?_⟩
  intro ν hν hs
  have hc := hF ν hs
  obtain ⟨T,ht⟩ := hc.maximize
  have hw : Wins F L (atom ν) T := ht
  exact ⟨⟨T,ht.1,hw.best hL.le⟩,hw.measure_gap hL,fun _ => hc.support hL,
    fun _ hu => ⟨hw.margin hL.le hu,hw.trace hL.le hu⟩⟩

omit [PartialOrder α] in
theorem outside_span {ν : Measure α} [IsFiniteMeasure ν] {a : ι → ℝ}
    (ha : ∀ x, atom ν x = ∑ i, a i * atom (μ i) x) (T : Finset α) :
    ν.real (T : Set α)ᶜ = ν.real Set.univ - ∑ i, a i * (μ i).real T := by
  rw [outside_atoms]
  simp only [ha]
  rw [Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_sum]
  unfold atom
  rw [sum_measureReal_singleton]

theorem real_span_fan (h : ∀ i, ChainFiniteOn (atoms (μ i))) :
    ∃ G : Finset (Finset α), (∀ T ∈ G, LinearSet T) ∧
      ∀ (ν : Measure α), IsFiniteMeasure ν → ∀ a : ι → ℝ,
        (∀ x, atom ν x = ∑ i, a i * atom (μ i) x) →
        IsLeast ((fun T : Finset α => ν.real Set.univ - ∑ i, a i * (μ i).real T) '' (G : Set _))
          (chainDistance ν) ∧
        ∀ U, BestChain ν U → positiveCore (atom ν) U ∈ G := by
  obtain ⟨F,hF⟩ := real_span_truncation μ h (L := 2) one_lt_two
  refine ⟨coreCandidates F,fun _ hT => (mem_coreCandidates.mp hT).1,?_⟩
  intro ν hν a ha
  obtain ⟨⟨T,hT,ht⟩,_,hs,_⟩ := hF ν hν ⟨a,ha⟩
  refine ⟨⟨⟨T,mem_coreCandidates.mpr ⟨ht.1,hT⟩,?_⟩,?_⟩,?_⟩
  · exact (outside_span μ ha T).symm.trans ht.2
  · rintro _ ⟨U,hU,rfl⟩
    exact (distance_le ν U (mem_coreCandidates.mp hU).1).trans_eq (outside_span μ ha U)
  intro U hU
  exact mem_coreCandidates.mpr ⟨(positiveCore_mem hU.1).1,hs U hU⟩

end ChainOptima
