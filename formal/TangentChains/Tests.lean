import TangentChains.Separating
import TangentChains.Witness

/-! Finitely many isolated points realize the prescribed maximum and
distinguish all parameters. All other isolated weights are zero. -/

noncomputable section
namespace TangentChains

open scoped Classical

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E} {R : E → ℝ}

structure Tests (w : Witness K R) where
  offset : E →ₗ[ℝ] ℝ
  isolated : ℕ → E →ₗ[ℝ] ℝ
  root : ∀ p ∈ K, w.h p ≤ offset p
  strict : ∀ p ∈ K, p ≠ 0 → w.h p < offset p
  legal : ∀ p ∈ K, ∀ n, 0 ≤ isolated n p ∧ isolated n p ≤ offset p + R p
  attain : ∀ p ∈ K, ∃ n, isolated n p = offset p + R p
  separate : ∀ p q, (∀ n, isolated n p = isolated n q) → p = q
  finite : (Function.support isolated).Finite

theorem enumerate_tests {β : Type*} [Zero β] (D : Finset β) :
    ∃ v : ℕ → β, (Function.support v).Finite ∧
      (∀ x ∈ D, ∃ j, v j = x) ∧ ∀ j, v j ∈ D ∨ v j = 0 := by
  obtain ⟨c,hc⟩ := Countable.exists_injective_nat D
  let v := Function.extend c (fun x : D => x.val) (fun _ => (0 : β))
  have hv (x : D) : v (c x) = x.val := hc.extend_apply _ _ x
  have hs (j) (hj : j ∉ Set.range c) : v j = 0 := Function.extend_apply' _ _ _ hj
  refine ⟨v,(Set.finite_range c).subset ?_,?_,?_⟩
  · intro j hj
    by_contra hn
    exact hj (hs j hn)
  · exact fun x hx => ⟨_,hv ⟨x,hx⟩⟩
  intro j
  by_cases he : j ∈ Set.range c
  · obtain ⟨x,rfl⟩ := he
    exact .inl ((hv x).symm ▸ x.property)
  exact .inr (hs j he)

variable [FiniteDimensional ℝ E]

theorem bound_tests (D : Finset (E →ₗ[ℝ] ℝ)) (hc : ConeHyp K) :
    ∃ d : E →ₗ[ℝ] ℝ, ∀ p ∈ K, 0 ≤ d p ∧ ∀ f ∈ D, |f p| ≤ d p := by
  obtain ⟨_,v,_,_,hv⟩ := hc.separating_family
  let c (f : E →ₗ[ℝ] ℝ) := ‖LinearMap.toContinuousLinearMap f‖
  have hn (f : E →ₗ[ℝ] ℝ) (_ : f ∈ D) : 0 ≤ c f := norm_nonneg _
  refine ⟨(∑ f ∈ D, c f) • v,?_⟩
  intro p hp
  rw [LinearMap.smul_apply,smul_eq_mul]
  have hb := hv p hp
  refine ⟨mul_nonneg (Finset.sum_nonneg hn) ((norm_nonneg _).trans hb),?_⟩
  intro f hf
  rw [← Real.norm_eq_abs]
  exact ((LinearMap.toContinuousLinearMap f).le_opNorm p).trans
    (mul_le_mul (Finset.single_le_sum hn hf) hb (norm_nonneg _) (Finset.sum_nonneg hn))

theorem tests_exist [Finite ι] (hc : ConeHyp K) (w : Witness K R)
    {F : ι → E →ₗ[ℝ] ℝ} (hm : MaximumOn K F R) : Nonempty (Tests w) := by
  letI := Fintype.ofFinite ι
  obtain ⟨U,_,hu,hsep,_⟩ := hc.separating_family
  obtain ⟨d,hd⟩ := bound_tests (U ∪ Finset.univ.image F) hc
  let a := w.h + d
  let D := U ∪ Finset.univ.image (fun i => a + F i)
  obtain ⟨v,hv,he,hs⟩ := enumerate_tests D
  refine ⟨⟨a,v,?_,?_,?_,?_,?_,hv⟩⟩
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
    have hh := (w.face p hp).1
    have hr := w.base p hp
    have hd' := (hd p hp).1
    change 0 ≤ v j p ∧ v j p ≤ w.h p + d p + R p
    rcases hs j with hj|hj
    · rcases Finset.mem_union.mp hj with hj|hj
      · have hb := (hd p hp).2 _ (Finset.mem_union_left _ hj)
        exact ⟨hu hj p hp,by linarith only [hh,hr,(le_abs_self _).trans hb]⟩
      obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hj
      have hb := (hd p hp).2 _ (Finset.mem_union_right U (Finset.mem_image_of_mem F (Finset.mem_univ i)))
      rw [← hi,LinearMap.add_apply]
      change 0 ≤ w.h p + d p + F i p ∧ _
      exact ⟨by linarith only [hh,(abs_le.mp hb).1],add_le_add le_rfl ((hm p hp).1 i)⟩
    rw [hj,LinearMap.zero_apply]
    exact ⟨le_rfl,add_nonneg (add_nonneg hh hd') hr⟩
  · intro p hp
    obtain ⟨i,hi⟩ := (hm p hp).2
    obtain ⟨j,hj⟩ := he _ (Finset.mem_union_right U
      (Finset.mem_image_of_mem (fun i => a + F i) (Finset.mem_univ i)))
    exact ⟨j,by rw [hj,LinearMap.add_apply,hi]⟩
  intro p q h
  apply hsep
  intro f hf
  obtain ⟨j,hj⟩ := he f (Finset.mem_union_left _ hf)
  rw [← hj,h]

end TangentChains
