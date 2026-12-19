import PeakFlat.NoSmallOperatorSubgroups
import PeakFlat.IdentityComponentQuotient
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.Separation.Regular
import Mathlib.Algebra.Group.Units.Hom

/-! A compact orthogonal image that kills the identity component of
its source has finite range. Clopen approximation and no small
operator subgroups give this directly, without assuming a Lie theorem. -/
noncomputable section
namespace PeakFlat.FiniteCompactOperatorImage
open Filter Set Topology Metric PeakFlat.NoSmallOperatorSubgroups PeakFlat.IdentityComponentQuotient
variable {G X B : Type*}

theorem clopen_between_component [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (x : X) {U : Set X} (hU : IsOpen U) (hSub : connectedComponent x ⊆ U) :
    ∃ W : Set X, IsClopen W ∧ x∈W ∧ W⊆U := by
  let J := { W : Set X // IsClopen W ∧ x∈W }
  let C := Uᶜ
  have hC : IsCompact C := hU.isClosed_compl.isCompact
  have h0 : C ∩ ⋂ j : J,(j : Set X)=∅ := by
    rw [←connectedComponent_eq_iInter_isClopen x]
    apply eq_empty_iff_forall_notMem.mpr
    exact fun y hy=>hy.1 (hSub hy.2)
  obtain ⟨F,hF⟩ := hC.elim_finite_subfamily_closed (fun j : J=>(j:Set X))
    (fun j=>j.2.1.1) h0
  let W : Set X := ⋂ j ∈ F,(j : Set X)
  refine ⟨W,isClopen_biInter_finset (fun j _=>j.2.1),Set.mem_iInter₂.mpr (fun j _=>j.2.2),?_⟩
  intro y hy
  by_contra hn
  have H : y∈C∩W := ⟨hn,hy⟩
  change C∩W=∅ at hF
  rw [hF] at H
  exact H

theorem compact_hom_range_finite_of_kills_component
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [NormedRing B] [NormedAlgebra ℝ B] (f : G →* B) (hf : Continuous f)
    (hKer : ∀ x∈connectedComponent (1 : G),f x=1) : (Set.range f).Finite := by
  let U := f ⁻¹' ball (1:B) (1/2)
  have hU : IsOpen U := isOpen_ball.preimage hf
  have hSub : connectedComponent (1 : G)⊆U := by
    intro x hx
    change f x∈ball (1:B) (1/2)
    rw [hKer x hx,mem_ball,dist_self]
    norm_num
  obtain ⟨W,hW,hW₁,hWU⟩ := clopen_between_component (1:G) hU hSub
  obtain ⟨H,hHW⟩ := IsTopologicalGroup.exist_openSubgroup_sub_clopen_nhds_of_one hW hW₁
  have hKill (x : G) (hx : x∈(H:Set G)) : f x=1 := by
    apply eq_one_of_all_powers_small
    intro n
    have Hx : x^n ∈ (H:Set G) := H.toSubgroup.pow_mem hx n
    have hu := hWU (hHW Hx)
    change f (x^n)∈ball (1:B) (1/2) at hu
    rw [mem_ball,dist_eq_norm,map_pow] at hu
    exact hu.le
  let F := f.toHomUnits
  have hH : (H:Set G)⊆(F.ker:Set G) := by
    intro x hx
    change F x=1
    exact Units.ext (hKill x hx)
  have hOpen : IsOpen (F.ker : Set G) :=
    F.ker.isOpen_of_mem_nhds (mem_of_superset (H.isOpen.mem_nhds H.one_mem) hH)
  letI : Finite (G ⧸ F.ker) := finite_quotient_of_compact_open F.ker hOpen
  let f' : G ⧸ F.ker → B := fun x=>(QuotientGroup.lift F.ker F (fun _ hx=>hx) x : B)
  apply (Set.finite_range f').subset
  rintro _ ⟨x,rfl⟩
  exact ⟨QuotientGroup.mk x,rfl⟩

#print axioms compact_hom_range_finite_of_kills_component
end PeakFlat.FiniteCompactOperatorImage
