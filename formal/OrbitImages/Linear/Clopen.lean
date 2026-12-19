import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.LocallyConstant.Basic

/-! In a compact Hausdorff topological group, every open set containing
the identity component contains all the powers of elements sufficiently
close to the identity. This uses clopens, without a Lie group assumption. -/

open Set Filter Topology

namespace OrbitLinear

variable {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]

theorem clopen_around_component (x : X) {U : Set X} (ho : IsOpen U)
    (hc : connectedComponent x ⊆ U) :
    ∃ C : Set X, IsClopen C ∧ x ∈ C ∧ C ⊆ U := by
  let N := {s : Set X // IsClopen s ∧ x ∈ s}
  haveI : Nonempty N := ⟨⟨univ, isClopen_univ, mem_univ x⟩⟩
  have hd : Directed Superset fun s : N => s.val := by
    rintro ⟨s, hs, hxs⟩ ⟨t, ht, hxt⟩
    exact ⟨⟨s ∩ t, hs.inter ht, ⟨hxs, hxt⟩⟩, inter_subset_left, inter_subset_right⟩
  rw [connectedComponent_eq_iInter_isClopen] at hc
  obtain ⟨s, hs⟩ := exists_subset_nhds_of_compactSpace hd
    (fun s => s.property.1.isClosed) (fun y hy => ho.mem_nhds (hc hy))
  exact ⟨s.val, s.property.1, s.property.2, hs⟩

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [CompactSpace G]

theorem powers_near_component {U : Set G} (ho : IsOpen U)
    (hc : connectedComponent (1 : G) ⊆ U) :
    ∀ᶠ g in 𝓝 (1 : G), ∀ n : ℕ, g ^ n ∈ U := by
  obtain ⟨C, hC, h1, hCU⟩ := clopen_around_component 1 ho hc
  have hsub : ({1} : Set G) ×ˢ C ⊆ (fun p : G × G => p.1 * p.2) ⁻¹' C := by
    rintro ⟨g,h⟩ ⟨(rfl : g = 1), hh⟩
    simpa using hh
  obtain ⟨V, Z, hV, _, h1V, hCZ, hmul⟩ :=
    generalized_tube_lemma isCompact_singleton hC.isClosed.isCompact
      (hC.isOpen.preimage continuous_mul) hsub
  filter_upwards [hV.mem_nhds (h1V (mem_singleton _))] with g hg n
  apply hCU
  induction n with
  | zero => simpa using h1
  | succ n ih =>
    rw [pow_succ']
    exact hmul (show (g,g^n) ∈ V ×ˢ Z from ⟨hg,hCZ ih⟩)

end OrbitLinear
