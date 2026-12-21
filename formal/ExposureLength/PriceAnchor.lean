import ExposureLength.PriceReserve

/-! Retaining a fixed independent sublist paid for by its joint kernel.
The empty anchor suffices for domination. -/

noncomputable section
namespace TangentChains.Deletion

open Reduction
open scoped Classical

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K C : Set E} {S T : Finset ι} {U D W : Submodule ℝ E}
    {F : ι → E →ₗ[ℝ] ℝ} {h : E →ₗ[ℝ] ℝ} {r : ℕ}
    {p i j : ι} {z : ι → E} {x : E}

open Module

variable [Fintype ι] {R : E → ℝ}

structure Anchor (K : Set E) (F : ι → E →ₗ[ℝ] ℝ) (R : E → ℝ)
    (S : Finset ι) : Prop where
  active : S ⊆ live K F R
  rank : S.card + finrank ℝ (jointKernel F S) ≤ finrank ℝ E
  signed : ∀ i ∈ S, boundedBy K R (-F i)
  capture : ∀ x ∈ K, (∀ i ∈ S, F i x ≤ 0) → x ∈ jointKernel F S

variable [FiniteDimensional ℝ E]

theorem empty_anchor (K : Set E) (F : ι → E →ₗ[ℝ] ℝ) (R : E → ℝ) :
    Anchor K F R ∅ := by
  refine ⟨Finset.empty_subset _,?_,by simp,fun _ _ _ => joint_iff.mpr (by simp)⟩
  rw [Finset.card_empty,zero_add]
  exact Submodule.finrank_le _

def coversOutside (K : Set E) (F : ι → E →ₗ[ℝ] ℝ) (R : E → ℝ) (S : Finset ι) :=
  ∀ x ∈ K, (∀ i ∈ S, F i x ≤ 0) → x ∈ Submodule.span ℝ (zeros K R)

theorem Anchor.choose (a : Anchor K F R S) (hk : ConeHyp K) (hm : MaximumOn K F R)
    (hr : ∀ x ∈ K, 0 ≤ R x) (hh : h ∈ DualFace K R) (hu : UnboundedRatio K R h) :
    ∃ t : Finset ι, t.Nonempty ∧ S ⊆ t ∧ t ⊆ live K F R ∧ coversOutside K F R t ∧
      t.card + 2 * finrank ℝ (Submodule.span ℝ (zeros K R)) + 1 ≤
        finrank ℝ E + finrank ℝ (flatSpace K R) := by
  have hd : Submodule.span ℝ (zeros K R) ≤ jointKernel F S :=
    fun _ hx => joint_iff.mpr fun _ hi => live_vanish (a.active hi) _ hx
  obtain ⟨t,ht,htc,hcov⟩ := active_count hk hm hr hd hh (r := 1) le_rfl
    (fun _ => reserve_joint hm hr hu a.signed)
  have he : coversOutside K F R (S ∪ t) := by
    intro x hx hf
    exact hcov x hx (a.capture _ hx fun _ hi => hf _ (Finset.mem_union_left _ hi))
      fun _ hi => hf _ (Finset.mem_union_right _ hi)
  refine ⟨S ∪ t,?_,Finset.subset_union_left,Finset.union_subset a.active ht,he,?_⟩
  · obtain ⟨x,hx,hp⟩ := positive_point hu
    by_contra h0
    have hU : Submodule.span ℝ (zeros K R) ≤ h.ker := Submodule.span_le.mpr
      fun y hy => LinearMap.mem_ker.mpr ((hh y hy.1).2 hy.2)
    exact hp.ne' (LinearMap.mem_ker.mp (hU (he _ hx fun i hi => (h0 ⟨i,hi⟩).elim)))
  have hc := Finset.card_union_le S t
  have ha := a.rank
  omega

theorem plain_active (hk : ConeHyp K) (hm : MaximumOn K F R)
    (hr : ∀ x ∈ K, 0 ≤ R x) :
    ∃ t : Finset ι, t.Nonempty ∧ t ⊆ live K F R ∧ coversOutside K F R t ∧
      t.card ≤ max 1 (finrank ℝ E + finrank ℝ (flatSpace K R) -
        2 * finrank ℝ (Submodule.span ℝ (zeros K R))) := by
  have hz : (0 : E →ₗ[ℝ] ℝ) ∈ DualFace K R := fun _ _ => ⟨le_rfl,fun _ => rfl⟩
  obtain ⟨s,hs,hc,he⟩ := active_count hk hm hr le_top hz (r := 0) (by decide) (by simp)
  rw [finrank_top] at hc
  rcases s.eq_empty_or_nonempty with he'|hn
  · obtain ⟨x,hx,hvan⟩ := spanning_contact hk hm hr
    obtain ⟨i,hi⟩ := (hm _ hx.1).2
    have hh : i ∈ live K F R := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,hvan _ (hi.trans hx.2)⟩
    refine ⟨{i},Finset.singleton_nonempty _,Finset.singleton_subset_iff.mpr hh,
      fun _ hy _ => he _ hy Submodule.mem_top (by simp [he']),?_⟩
    rw [Finset.card_singleton]
    exact le_max_left _ _
  exact ⟨s,hn,hs,fun _ hx => he _ hx Submodule.mem_top,by omega⟩

end TangentChains.Deletion
