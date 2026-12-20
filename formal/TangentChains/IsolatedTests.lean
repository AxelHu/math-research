import TangentChains.Tests

/-! A finite bank of isolated tests for the domination criterion.
Only one nonnegative form in the dual face is required. -/

noncomputable section
namespace TangentChains

open scoped Classical

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E} {R : E → ℝ}
    {h : E →ₗ[ℝ] ℝ}

structure Comb (K : Set E) (R : E → ℝ) (h : E →ₗ[ℝ] ℝ) where
  base : ∀ p ∈ K, 0 ≤ R p
  face : h ∈ DualFace K R
  offset : E →ₗ[ℝ] ℝ
  isolated : ℕ → E →ₗ[ℝ] ℝ
  root : ∀ p ∈ K, h p ≤ offset p
  strict : ∀ p ∈ K, p ≠ 0 → h p < offset p
  legal : ∀ p ∈ K, ∀ n, 0 ≤ isolated n p ∧ isolated n p ≤ offset p + R p
  attain : ∀ p ∈ K, ∃ n, isolated n p = offset p + R p
  separate : ∀ p q, (∀ n, isolated n p = isolated n q) → p = q
  finite : (Function.support isolated).Finite

variable [FiniteDimensional ℝ E]

theorem comb_exists [Finite ι] (hc : ConeHyp K) (hr : ∀ p ∈ K, 0 ≤ R p)
    (hface : h ∈ DualFace K R) {F : ι → E →ₗ[ℝ] ℝ} (hm : MaximumOn K F R) :
    Nonempty (Comb K R h) := by
  letI := Fintype.ofFinite ι
  obtain ⟨U,_,hu,hsep,_⟩ := hc.separating_family
  obtain ⟨d,hd⟩ := bound_tests (U ∪ Finset.univ.image F) hc
  let a := h + d
  let D := U ∪ Finset.univ.image (fun i => a + F i)
  obtain ⟨v,hv,he,hs⟩ := enumerate_tests D
  refine ⟨⟨hr,hface,a,v,?_,?_,?_,?_,?_,hv⟩⟩
  · exact fun p hp => le_add_of_nonneg_right (hd p hp).1
  · intro p hp hne
    refine lt_add_of_pos_right _ (lt_of_le_of_ne (hd p hp).1 ?_)
    intro hz
    apply hne
    apply hsep
    intro f hf
    rw [map_zero]
    have hu' := (hd p hp).2 f (Finset.mem_union_left _ hf)
    exact abs_nonpos_iff.mp (hu'.trans_eq hz.symm)
  · intro p hp j
    have hh := (hface p hp).1
    have hR := hr p hp
    have hd' := (hd p hp).1
    change 0 ≤ v j p ∧ v j p ≤ h p + d p + R p
    rcases hs j with hj|hj
    · rcases Finset.mem_union.mp hj with hj|hj
      · have hb := (hd p hp).2 _ (Finset.mem_union_left _ hj)
        exact ⟨hu hj p hp,by linarith only [hh,hR,(le_abs_self _).trans hb]⟩
      obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hj
      have hb := (hd p hp).2 _ (Finset.mem_union_right U (Finset.mem_image_of_mem F (Finset.mem_univ i)))
      rw [← hi,LinearMap.add_apply]
      change 0 ≤ h p + d p + F i p ∧ _
      exact ⟨by linarith only [hh,(abs_le.mp hb).1],add_le_add le_rfl ((hm p hp).1 i)⟩
    rw [hj,LinearMap.zero_apply]
    exact ⟨le_rfl,add_nonneg (add_nonneg hh hd') hR⟩
  · intro p hp
    obtain ⟨i,hi⟩ := (hm p hp).2
    obtain ⟨j,hj⟩ := he _ (Finset.mem_union_right U
      (Finset.mem_image_of_mem (fun i => a + F i) (Finset.mem_univ i)))
    exact ⟨j,by rw [hj,LinearMap.add_apply,hi]⟩
  intro p q heq
  apply hsep
  intro f hf
  obtain ⟨j,hj⟩ := he f (Finset.mem_union_left _ hf)
  rw [← hj,heq]

end TangentChains
