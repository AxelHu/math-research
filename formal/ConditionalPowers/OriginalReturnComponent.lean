import ConditionalPowers.OriginalReturnRoot
import Mathlib.Topology.Algebra.Group.ClosedSubgroup

/-! The finite group label is the actual quotient by the identity
component of the closed return group. An unsynchronized tuple can lie
outside this group, so its label need not respect multiplication. -/

noncomputable section
open Set Topology
namespace ConditionalPowers.OriginalReturnClass
open OriginalSourceFamilies OriginalReturnWords
open scoped OriginalRotationTopology

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (S : Base F)

def identityPart : Subgroup (fullGroup S) :=
  Subgroup.connectedComponentOfOne (fullGroup S)

scoped instance partNormal : (identityPart S).Normal where
  conj_mem := by
    intro x hx g
    have h := (IsTopologicalGroup.continuous_conj g).image_connectedComponent_subset 1
    simp only [mul_one,mul_inv_cancel] at h
    exact h ⟨x,hx,rfl⟩

def component : Subgroup (Rotation S) :=
  (identityPart S).map (fullGroup S).subtype

theorem component_mem (g : fullGroup S) :
    (g : Rotation S) ∈ component S ↔ g ∈ identityPart S := by
  constructor
  · rintro ⟨x,hx,e⟩
    exact (fullGroup S).subtype_injective e ▸ hx
  · exact fun h => Subgroup.mem_map_of_mem _ h

theorem component_closed : IsClosed (component S : Set (Rotation S)) := by
  have hc : IsClosed (fullGroup S : Set (Rotation S)) := Subgroup.isClosed_topologicalClosure _
  have hh : IsClosed (identityPart S : Set (fullGroup S)) := isClosed_connectedComponent
  exact hc.isClosedEmbedding_subtypeVal.isClosedMap _ hh

abbrev Components := fullGroup S ⧸ identityPart S

def componentValue (w : Words S.A) : Components S := by
  classical
  exact if h : rotation S w ∈ fullGroup S then
    QuotientGroup.mk' (identityPart S) ⟨rotation S w,h⟩ else 1

theorem value_of_mem {w : Words S.A} (h : rotation S w ∈ fullGroup S) :
    componentValue S w = QuotientGroup.mk' (identityPart S) ⟨rotation S w,h⟩ := by
  classical
  exact dif_pos h

def componentLabel : Label S.d (Components S) where
  read := componentValue S
  prod := by
    intro w v s t hw hv
    rw [value_of_mem S (loop_mem S (hw.joined hv)),value_of_mem S (loop_mem S hw),
      value_of_mem S (loop_mem S hv),←map_mul]
    apply congrArg (QuotientGroup.mk' (identityPart S))
    exact Subtype.ext (rotation_prod S w v)

theorem neutral_iff (w : Block S) :
    w ∈ neutral S (componentLabel S) ↔ readBlock (rotation S) w ∈ component S := by
  let g : fullGroup S := ⟨rotation S w.letters,loop_mem S w.sync⟩
  change componentValue S w.letters = 1 ↔ g.val ∈ component S
  rw [value_of_mem S g.property,component_mem S g]
  exact QuotientGroup.eq_one_iff g

end ConditionalPowers.OriginalReturnClass
