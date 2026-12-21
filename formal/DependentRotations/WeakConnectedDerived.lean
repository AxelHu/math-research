import DependentRotations.WeakTwoExact

/-!
# The closed derived group of the identity component is connected

This argument applies to arbitrary topological groups.
-/

namespace DependentRotations.Mixing.Two
open scoped commutatorElement

variable {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]

local notation "A" => Subgroup.connectedComponentOfOne K
local notation "H" => closedDerived K

theorem into_component (x y : A) :
    ⁅x.val,y.val⁆ ∈ (Subgroup.connectedComponentOfOne H).map (H).subtype := by
  let f (z : A) : H :=
    ⟨⁅z.val,y.val⁆,(componentDerived K).le_topologicalClosure
      (Subgroup.commutator_mem_commutator z.property y.property)⟩
  have hc : Continuous f := by
    unfold f
    simp only [commutatorElement_def]
    fun_prop
  have hf : f 1 = 1 := by
    apply Subtype.ext
    simp [f,commutatorElement_def]
  have ht : IsConnected (Set.range f) := by
    haveI : ConnectedSpace A := isConnected_iff_connectedSpace.mp isConnected_connectedComponent
    exact isConnected_range hc
  have hh := ht.isPreconnected.subset_connectedComponent (show 1 ∈ Set.range f from ⟨1,hf⟩)
  exact ⟨f x,hh (Set.mem_range_self x),rfl⟩

theorem closedDerived_connected : ConnectedSpace H := by
  let C := Subgroup.connectedComponentOfOne H
  have hc : IsClosed (C : Set H) := isClosed_connectedComponent
  have hh : IsClosed (H : Set K) := (componentDerived K).isClosed_topologicalClosure
  have hi : IsClosed (C.map (H).subtype : Set K) :=
    hh.isClosedEmbedding_subtypeVal.isClosedMap _ hc
  have hl : componentDerived K ≤ C.map (H).subtype := by
    apply Subgroup.commutator_le.mpr
    intro x hx y hy
    exact into_component ⟨x,hx⟩ ⟨y,hy⟩
  have hs : H ≤ C.map (H).subtype := (componentDerived K).topologicalClosure_minimal hl hi
  have he : C.map (H).subtype = H := by
    apply le_antisymm _ hs
    rintro _ ⟨x,_,rfl⟩
    exact x.property
  have hh' : IsConnected (C.map (H).subtype : Set K) :=
    (show IsConnected (C : Set H) from isConnected_connectedComponent).image _
      continuous_subtype_val.continuousOn
  rw [he] at hh'
  exact isConnected_iff_connectedSpace.mp hh'

end DependentRotations.Mixing.Two
