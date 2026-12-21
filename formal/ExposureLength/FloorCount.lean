import ExposureLength.FloorPrice

/-! Combine the independent sublists with the residual strict
cover. If neither contributes a row, keep any original live row. -/

noncomputable section
namespace TangentChains.Minorants

open Reduction Deletion LimitRank Module
open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} {R : E → ℝ} {g h f : E →ₗ[ℝ] ℝ}
    {D : Submodule ℝ (E →ₗ[ℝ] ℝ)} {x : E}

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
    {F : ι → E →ₗ[ℝ] ℝ} {G : κ → E →ₗ[ℝ] ℝ} {s t : Finset ι}
variable [FiniteDimensional ℝ E]

theorem Rows.cover (a : Rows K R F G s) (hk : ConeHyp K) (hm : MaximumOn K F R)
    (hr : ∀ x ∈ K, 0 ≤ R x) :
    ∃ t : Finset ι, s ⊆ t ∧ t ⊆ live K F R ∧ coversOutside K F R t ∧
      t.card ≤ activeBudget K R (Fintype.card κ) := by
  obtain ⟨h,hh,hres⟩ := reserve hm hr a.signed
  have hu : Submodule.span ℝ (zeros K R) ≤ jointKernel F s :=
    fun _ hx => joint_iff.mpr fun _ hi => live_vanish (a.active hi) _ hx
  obtain ⟨t,ht,hc,hcov⟩ := section_count hk hm hr hu hh hres
  have he : coversOutside K F R (s ∪ t) := by
    intro x hx hw
    exact hcov x hx (a.capture _ hx fun _ hi => hw _ (Finset.mem_union_left _ hi))
      fun _ hi => hw _ (Finset.mem_union_right _ hi)
  have hw : jointKernel F s ⊓ flatSpace K R ≤ flatSpace K R := inf_le_right
  have hg := budget_dim (signed_kernel hm hr a.signed)
  exact ⟨s ∪ t,Finset.subset_union_left,Finset.union_subset a.active ht,he,
    (Finset.card_union_le s t).trans (raw_price (Submodule.finrank_le _)
      (Submodule.finrank_mono (inside_section hu)) (Submodule.finrank_mono hw)
      (controlled_le K R) hg a.price hc)⟩

theorem Rows.complete (a : Rows K R F G s) (hk : ConeHyp K) (hm : MaximumOn K F R)
    (hr : ∀ x ∈ K, 0 ≤ R x) :
    ∃ t : Finset ι, t.Nonempty ∧ s ⊆ t ∧ t ⊆ live K F R ∧ coversOutside K F R t ∧
      t.card ≤ activeBudget K R (Fintype.card κ) := by
  obtain ⟨t,hsub,ht,hcov,hc⟩ := a.cover hk hm hr
  rcases t.eq_empty_or_nonempty with he | hn
  · subst t
    obtain ⟨x,hx,hvan⟩ := spanning_contact hk hm hr
    obtain ⟨i,hi⟩ := (hm _ hx.1).2
    have hh : i ∈ live K F R := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,hvan _ (hi.trans hx.2)⟩
    refine ⟨{i},Finset.singleton_nonempty _,Finset.Subset.trans hsub (Finset.empty_subset _),
      Finset.singleton_subset_iff.mpr hh,fun _ hy _ => hcov _ hy (by simp),?_⟩
    rw [Finset.card_singleton]
    exact raw_positive _ _ _ _ _ _
  exact ⟨t,hn,hsub,ht,hcov,hc⟩

end TangentChains.Minorants
