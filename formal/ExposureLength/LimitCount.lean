import ExposureLength.LimitFamily

/-! Combine the support rows with the residual active cover.
Two transverse dimensions cancel the entire cost of the
common kernel except for a single extra row. -/

noncomputable section
namespace TangentChains.LimitRank

open Reduction Deletion Module
open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} {R : E → ℝ} {g h f : E →ₗ[ℝ] ℝ}
    {D : Submodule ℝ (E →ₗ[ℝ] ℝ)} {x : E}

theorem family_price {m d p u a b : ℕ} (hm : 2 ≤ m) (hpd : p ≤ d)
    (hs : a ≤ m * (d-p)) (ht : b + 2 * u + 3 ≤ 2 * p) :
    a + b ≤ m * (d-u-2) + 1 := by
  have hd : d-u-2 = (d-p) + (p-u-2) := by omega
  have hb := Nat.mul_le_mul_right (p-u-2) hm
  rw [hd,Nat.mul_add]
  omega

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
    {F : ι → E →ₗ[ℝ] ℝ} {G : κ → E →ₗ[ℝ] ℝ} {s : Finset ι}
variable [FiniteDimensional ℝ E]

theorem Chosen.complete (a : Chosen K R F G s) (hk : ConeHyp K) (hm : MaximumOn K F R)
    (hr : ∀ x ∈ K, 0 ≤ R x) (hf : ¬Stable K R) (hn : 2 ≤ Fintype.card κ) :
    ∃ t : Finset ι, t.Nonempty ∧ s ⊆ t ∧ t ⊆ live K F R ∧ coversOutside K F R t ∧
      t.card ≤ Fintype.card κ *
        (finrank ℝ E - finrank ℝ (Submodule.span ℝ (zeros K R)) - 2) + 1 := by
  obtain ⟨h,hh,hb⟩ := normal_outside hr hf
  have hu := not_bound_ratio hh hb
  have hd : Submodule.span ℝ (zeros K R) ≤ jointKernel F s :=
    fun _ hx => joint_iff.mpr fun _ hi => live_vanish (a.active hi) _ hx
  obtain ⟨t,ht,htc,hcov⟩ := section_active hk hm hr hf hd (signed_kernel hm hr a.signed)
    hh (reserve_joint hm hr hu a.signed)
  have he : coversOutside K F R (s ∪ t) := by
    intro x hx hw
    exact hcov x hx (a.capture _ hx fun _ hi => hw _ (Finset.mem_union_left _ hi))
      fun _ hi => hw _ (Finset.mem_union_right _ hi)
  refine ⟨s ∪ t,?_,Finset.subset_union_left,Finset.union_subset a.active ht,he,?_⟩
  · obtain ⟨x,hx,hp⟩ := positive_point hu
    by_contra h0
    have hU : Submodule.span ℝ (zeros K R) ≤ h.ker := Submodule.span_le.mpr
      fun y hy => LinearMap.mem_ker.mpr ((hh y hy.1).2 hy.2)
    exact hp.ne' (LinearMap.mem_ker.mp (hU (he _ hx fun i hi => (h0 ⟨i,hi⟩).elim)))
  exact (Finset.card_union_le s t).trans
    (family_price hn (Submodule.finrank_le _) a.price htc)

end TangentChains.LimitRank
