import KleinCorrelations.Split
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic

/-! # Commutators of two kernels with cyclic common-component quotient -/

namespace KleinCorrelations

open scoped commutatorElement
open Subgroup

variable {G : Type*} [Group G]
variable {N M : Subgroup G} [N.Normal] [M.Normal]

private lemma lift_generator (join : N ⊔ M = ⊤) [IsCyclic (G ⧸ M)] :
    ∃ n ∈ N, (⊤ : Subgroup G) ≤ M ⊔ zpowers n ∧ N ≤ (M ⊓ N) ⊔ zpowers n := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G ⧸ M)
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective M g
  obtain ⟨n, hn, m, hm, rfl⟩ := mem_sup_of_normal_right.mp (join.ge (mem_top x))
  rw [map_mul, QuotientGroup.mk'_apply _ m, (QuotientGroup.eq_one_iff _).mpr hm, mul_one] at hg
  have decomp (y : G) : ∃ z ∈ zpowers n, z⁻¹ * y ∈ M := by
    obtain ⟨k, hk⟩ := mem_zpowers_iff.mp (hg (QuotientGroup.mk' M y))
    rw [← map_zpow] at hk
    exact ⟨n ^ k, mem_zpowers_iff.mpr ⟨k, rfl⟩, QuotientGroup.eq.mp hk⟩
  refine ⟨n, hn, ?_, ?_⟩
  · intro y _
    obtain ⟨z, hz, hy⟩ := decomp y
    rw [sup_comm]
    exact mem_sup_of_normal_right.mpr ⟨z, hz, _, hy, mul_inv_cancel_left z y⟩
  · intro y hy
    obtain ⟨z, hz, hm⟩ := decomp y
    rw [sup_comm]
    have hz' : z ∈ N := zpowers_le.mpr hn hz
    exact mem_sup_of_normal_right.mpr
      ⟨z, hz, _, ⟨hm, N.mul_mem (N.inv_mem hz') hy⟩, mul_inv_cancel_left z y⟩

/-- One of the two quotients is cyclic. -/
theorem cyclic_kernel (join : N ⊔ M = ⊤) [IsCyclic (G ⧸ M)] :
    ⁅N, M⁆ = ⁅N, (⊤ : Subgroup G)⁆ := by
  obtain ⟨n, hn, htop, hsub⟩ := lift_generator join
  refine le_antisymm (commutator_mono le_rfl le_top) ?_
  rw [commutator_comm N M, commutator_comm N ⊤]
  refine (collect htop le_rfl).trans (sup_le le_rfl ?_)
  rw [commutator_comm (zpowers n)]
  refine (collect hsub (commutator_mono inf_le_left (zpowers_le.mpr hn))).trans (sup_le le_rfl ?_)
  apply commutator_le.mpr
  intro a ha b hb
  obtain ⟨i, rfl⟩ := mem_zpowers_iff.mp ha
  obtain ⟨j, rfl⟩ := mem_zpowers_iff.mp hb
  rw [((Commute.refl n).zpow_zpow i j).commutator_eq]
  exact one_mem _

/-- If both quotients are cyclic the two kernels produce the whole derived group. -/
theorem cyclic_both (join : N ⊔ M = ⊤) [IsCyclic (G ⧸ M)] [IsCyclic (G ⧸ N)] :
    ⁅N, M⁆ = ⁅(⊤ : Subgroup G), ⊤⁆ := by
  refine le_antisymm (commutator_mono le_top le_top) ?_
  have hm : ⁅M, (⊤ : Subgroup G)⁆ = ⁅N,M⁆ := by
    rw [← cyclic_kernel ((sup_comm M N).trans join), commutator_comm M]
  refine (collect join.ge (cyclic_kernel join).ge).trans (sup_le le_rfl hm.le)

end KleinCorrelations
