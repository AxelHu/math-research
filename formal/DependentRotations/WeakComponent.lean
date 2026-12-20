import DependentRotations.WeakIndex
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.GroupTheory.Commutator.Basic

/-!
# The connected component and the virtually abelian quotient

Compactness and local connectedness suffice for this step. In particular
the argument also works with the closure of the derived subgroup, so it
never invokes closedness of the derived subgroup as a Lie group theorem.
-/

noncomputable section
namespace DependentRotations.Mixing
open scoped commutatorElement

variable {K : Type*} [Group K]

theorem abelian_quotient_image (A H : Subgroup K) [H.Normal] (h : ⁅A,A⁆ ≤ H) :
    IsMulCommutative (A.map (QuotientGroup.mk' H)) := by
  refine ⟨⟨fun x y => ?_⟩⟩
  apply Subtype.ext
  change x.val * y.val = y.val * x.val
  obtain ⟨u,hu,hx⟩ := Subgroup.mem_map.mp x.property
  obtain ⟨v,hv,hy⟩ := Subgroup.mem_map.mp y.property
  rw [← hx, ← hy, ← commutatorElement_eq_one_iff_mul_comm, ← map_commutatorElement,
    QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
  exact h (Subgroup.commutator_mem_commutator hu hv)

theorem finite_quotient_image (A H : Subgroup K) [H.Normal] [A.FiniteIndex] :
    (A.map (QuotientGroup.mk' H)).FiniteIndex := by
  refine ⟨Nat.ne_of_gt (Nat.pos_of_dvd_of_pos
    (A.index_map_dvd (QuotientGroup.mk'_surjective H)) ?_)⟩
  exact Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero

variable [TopologicalSpace K] [IsTopologicalGroup K]

theorem component_normal : (Subgroup.connectedComponentOfOne K).Normal := by
  constructor
  intro g hg x
  have hc : Continuous (fun y : K => x*y*x⁻¹) :=
    (continuous_const.mul continuous_id).mul continuous_const
  have hi := hc.image_connectedComponent_subset 1
  rw [mul_one, mul_inv_cancel] at hi
  exact hi ⟨g,hg,rfl⟩

def componentDerived (K : Type*) [Group K] [TopologicalSpace K] [IsTopologicalGroup K] :
    Subgroup K := ⁅Subgroup.connectedComponentOfOne K,Subgroup.connectedComponentOfOne K⁆

theorem componentDerived_normal : (componentDerived K).Normal := by
  haveI : (Subgroup.connectedComponentOfOne K).Normal := component_normal
  unfold componentDerived
  infer_instance

def closedDerived (K : Type*) [Group K] [TopologicalSpace K] [IsTopologicalGroup K] :
    Subgroup K := (componentDerived K).topologicalClosure

theorem closedDerived_normal : (closedDerived K).Normal := by
  haveI : (componentDerived K).Normal := componentDerived_normal
  exact Subgroup.is_normal_topologicalClosure _

variable [CompactSpace K]

theorem closedDerived_compact : CompactSpace (closedDerived K) :=
  isCompact_iff_compactSpace.mp (componentDerived K).isClosed_topologicalClosure.isCompact

theorem component_finite_index [LocallyConnectedSpace K] :
    (Subgroup.connectedComponentOfOne K).FiniteIndex := by
  let A := Subgroup.connectedComponentOfOne K
  haveI : Finite (K ⧸ A) := A.quotient_finite_of_isOpen isOpen_connectedComponent
  exact Subgroup.finiteIndex_of_finite_quotient

theorem virtually_abelian_quotient [LocallyConnectedSpace K] (H : Subgroup K) [H.Normal]
    (h : componentDerived K ≤ H) :
    ∃ J : Subgroup (K ⧸ H), J.FiniteIndex ∧ IsMulCommutative J := by
  haveI : (Subgroup.connectedComponentOfOne K).FiniteIndex := component_finite_index
  exact ⟨_,finite_quotient_image (Subgroup.connectedComponentOfOne K) H,
    abelian_quotient_image _ _ h⟩

end DependentRotations.Mixing
