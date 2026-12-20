import ChainOptima.Positive.Model

/-! An optimal-value formula can be converted to a list of chains
without adding any index. On a common region, all universal optima
are controlled by the single law at a finite spanning sum. -/

noncomputable section
namespace ChainOptima.Positive

open SharpChain SharpChain.Sample MeasureTheory
open scoped Classical

variable {E α : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace α] [PartialOrder α]

theorem spanning_tests (S : Set E) :
    ∃ U : Finset E, (U:Set E) ⊆ S ∧
      ∀ f : E →ₗ[ℝ] ℝ, (∀ p ∈ U, f p = 0) → ∀ p ∈ S, f p = 0 := by
  obtain ⟨U,hu,_,he,_⟩ := Submodule.exists_finset_span_eq_linearIndepOn ℝ S
  refine ⟨U,hu,fun f hf p hp => ?_⟩
  have hsub : Submodule.span ℝ S ≤ LinearMap.ker f := by
    rw [← he]
    exact Submodule.span_le.mpr (fun x hx => LinearMap.mem_ker.mpr (hf x hx))
  exact LinearMap.mem_ker.mp (hsub (Submodule.subset_span hp))

namespace Family

variable (C : Family E α) {g : E →ₗ[ℝ] ℝ}

theorem common_winner (hg : C.upper g) :
    ∃ T, LinearSet T ∧ ∀ p ∈ C.region g, BestChain (C.law p) T := by
  obtain ⟨U,hu,he⟩ := spanning_tests (C.region g)
  have hs := C.region_sum hg hu
  obtain ⟨T,ht⟩ := C.attained hs.1
  let f := C.cost T - g
  have hsum : ∑ p ∈ U, f p = 0 := by
    unfold f
    rw [← map_sum,LinearMap.sub_apply,((C.best_iff hs.1).mp ht).2,hs.2,sub_self]
  have hnn : ∀ p ∈ U, 0 ≤ f p := by
    intro p hp
    unfold f
    rw [LinearMap.sub_apply,← (hu hp).2]
    exact sub_nonneg.mpr (C.cost_upper ht.1 p (hu hp).1)
  have hh := he f ((Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum)
  refine ⟨T,ht.1,fun p hp => (C.best_iff hp.1).mpr ⟨ht.1,?_⟩⟩
  rw [hp.2]
  exact sub_eq_zero.mp (hh p hp)

theorem formula_iff_list (ι : Type*) :
    (∃ g : ι → E →ₗ[ℝ] ℝ, C.formula g) ↔ (∃ U : ι → Finset α, C.list U) := by
  constructor
  · rintro ⟨g,hg,he⟩
    choose U hu hb using (fun i => C.common_winner (hg i))
    refine ⟨U,hu,fun p hp => ?_⟩
    obtain ⟨i,hi⟩ := he p hp
    exact ⟨i,hb i p ⟨hp,hi⟩⟩
  rintro ⟨U,hu,he⟩
  refine ⟨fun i => C.cost (U i),fun i => C.cost_upper (hu i),fun p hp => ?_⟩
  obtain ⟨i,hi⟩ := he p hp
  exact ⟨i,((C.best_iff hp).mp hi).2.symm⟩

variable [MeasurableSingletonClass α]

theorem common_support (hg : C.upper g) {S : Set E} (hS : S ⊆ C.region g) :
    ∃ F : Finset α, ∀ T, LinearSet T → (∀ p ∈ S, BestChain (C.law p) T) →
      ∀ p ∈ S, positiveCore (atom (C.law p)) T ⊆ F := by
  obtain ⟨U,hu,he⟩ := spanning_tests S
  have hs := C.region_sum hg (hu.trans hS)
  obtain ⟨F,hF⟩ := ((gap_criterion _).mp (C.gap hs.1)).capture one_lt_two
  refine ⟨F,fun T hT ht p hp x hx => ?_⟩
  have hb : BestChain (C.law (∑ q ∈ U, q)) T := by
    apply (C.best_iff hs.1).mpr
    refine ⟨hT,?_⟩
    rw [hs.2,map_sum,map_sum]
    refine Finset.sum_congr rfl fun q hq => ?_
    have hq' := hS (hu hq)
    exact ((C.best_iff hq'.1).mp (ht q (hu hq))).2.trans hq'.2
  obtain ⟨hx,hp'⟩ := Finset.mem_filter.mp hx
  apply hF.support one_lt_two hb
  refine Finset.mem_filter.mpr ⟨hx,?_⟩
  by_contra! hn
  have hz : C.mass {x} (∑ q ∈ U, q) = 0 := by
    rw [C.eval hs.1]
    exact le_antisymm hn measureReal_nonneg
  rw [map_sum] at hz
  have hnn (q : E) (hq : q ∈ U) : 0 ≤ C.mass {x} q := by
    rw [C.eval (hS (hu hq)).1]
    exact measureReal_nonneg
  have hh := he _ ((Finset.sum_eq_zero_iff_of_nonneg hnn).mp hz) p hp
  rw [C.eval (hS hp).1] at hh
  exact hp'.ne' hh

end Family

end ChainOptima.Positive
