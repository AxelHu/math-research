module
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# A line and a hyperplane adapted to two flags
-/

@[expose] public section

namespace PhasePrices.ChainComparison
noncomputable section

namespace Flags
open Submodule
variable {k E : Type*} [Field k] [AddCommGroup E] [Module k E]
  {α β : Type*} [LinearOrder α] [Fintype α] [LinearOrder β] [Fintype β]

lemma first {p : α → Prop} (hp : ∃ i, p i) :
    ∃ i, p i ∧ ∀ j, p j → i ≤ j := by
  classical
  let s := Finset.univ.filter p
  have hs : s.Nonempty := hp.imp fun _ h => Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
  obtain ⟨i,hi,hmin⟩ := s.exists_min_image id hs
  exact ⟨i,(Finset.mem_filter.mp hi).2,fun j hj =>
    hmin j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩)⟩

/-- A line at the earliest step that meets the current space. -/
lemma early (H : Submodule k E) (hH : H ≠ ⊥)
    {U : α → Submodule k E} (hU : Monotone U) :
    ∃ v ∈ H, v ≠ 0 ∧ ∀ i, v ∈ U i ∨ H ⊓ U i = ⊥ := by
  by_cases h : ∃ i, H ⊓ U i ≠ ⊥
  · obtain ⟨i,hi,hmin⟩ := first h
    obtain ⟨v,hv,hne⟩ := exists_mem_ne_zero_of_ne_bot hi
    refine ⟨v,hv.1,hne,fun j => or_iff_not_imp_right.mpr fun hj => ?_⟩
    exact hU (hmin j hj) hv.2
  · push Not at h
    obtain ⟨v,hv,hne⟩ := exists_mem_ne_zero_of_ne_bot hH
    exact ⟨v,hv,hne,fun i => Or.inr (h i)⟩

/-- The last step of the other flag avoiding a line, or zero. -/
lemma late {v : E} (hv : v ≠ 0) {V : β → Submodule k E} (hV : Monotone V) :
    ∃ L : Submodule k E, v ∉ L ∧ ∀ j, v ∈ V j ∨ V j ≤ L := by
  by_cases h : ∃ j, v ∉ V j
  · obtain ⟨j,hj,hmax⟩ := first (α := βᵒᵈ)
      (p := fun j => v ∉ V (OrderDual.ofDual j)) h
    exact ⟨_,hj,fun i => or_iff_not_imp_left.mpr fun hi => hV (hmax i hi)⟩
  · push Not at h
    exact ⟨⊥,by simpa using hv,fun i => Or.inl (h i)⟩

lemma cut {v : E} {L : Submodule k E} (hv : v ∉ L) :
    ∃ N : Submodule k E, L ≤ N ∧ v ∉ N ∧ ∀ x : E, ∃ a : k, x - a • v ∈ N := by
  obtain ⟨M,hM⟩ := (L ⊔ k ∙ v).exists_isCompl
  refine ⟨L ⊔ M,le_sup_left,?_,?_⟩
  · intro h
    obtain ⟨y,hy,z,hz,he⟩ := mem_sup.mp h
    have hz' : z ∈ L ⊔ k ∙ v := by
      rw [eq_sub_of_add_eq' he]
      exact sub_mem (mem_sup_right (mem_span_singleton_self v)) (mem_sup_left hy)
    have : z = 0 := disjoint_def.mp hM.disjoint z hz' hz
    rw [this,add_zero] at he
    exact hv (he ▸ hy)
  · intro x
    have hx : x ∈ (L ⊔ k ∙ v) ⊔ M := hM.sup_eq_top.symm ▸ mem_top
    obtain ⟨y,hy,z,hz,rfl⟩ := mem_sup.mp hx
    obtain ⟨u,hu,w,hw,rfl⟩ := mem_sup.mp hy
    obtain ⟨a,rfl⟩ := mem_span_singleton.mp hw
    refine ⟨a,?_⟩
    rw [add_right_comm,add_sub_cancel_right]
    exact mem_sup.mpr ⟨_,hu,_,hz,rfl⟩

end Flags

end
end PhasePrices.ChainComparison
