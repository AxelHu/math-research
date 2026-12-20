import ConditionalPowers.OriginalReturnComponent
import ConditionalPowers.OriginalReturnFiniteIndex

/-! The synchronized neutral rotations generate the identity component
densely. Its finite index follows from compactness and linearity. The midpoint argument then
supplies a fixed finite list with the same property. -/

noncomputable section
open Set Topology
namespace ConditionalPowers.OriginalReturnClass
open OriginalSourceFamilies OriginalReturnWords ResonantClocks.Resonance
open scoped OriginalRotationTopology

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (S : Base F)

def rotationGroup (D : Set (Block S)) : Subgroup (Rotation S) :=
  (Subgroup.closure (readBlock (rotation S) '' D)).topologicalClosure

theorem rotationGroup_mono {D E : Set (Block S)} (h : D ⊆ E) :
    rotationGroup S D ≤ rotationGroup S E :=
  Subgroup.topologicalClosure_mono (Subgroup.closure_mono (image_mono h))

scoped instance finite_parts : (identityPart S).FiniteIndex := by
  have hc : IsClosed (fullGroup S : Set (Rotation S)) := Subgroup.isClosed_topologicalClosure _
  letI : CompactSpace (fullGroup S) := hc.isClosedEmbedding_subtypeVal.compactSpace
  exact OriginalRotationTopology.finite_components (fullGroup S)

theorem dense_component :
    rotationGroup S (neutral S (componentLabel S)) = component S := by
  apply le_antisymm
  · apply Subgroup.topologicalClosure_minimal _ _ (component_closed S)
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨w,hw,rfl⟩
    exact (neutral_iff S w).mp hw
  have ho := (identityPart S).isOpen_of_isClosed_of_finiteIndex isClosed_connectedComponent
  obtain ⟨U,hU,e⟩ := isOpen_induced_iff.mp ho
  let K := Subgroup.closure (readBlock (rotation S) '' neutral S (componentLabel S))
  have hsub : U ∩ (loops S : Set (Rotation S)) ⊆ (K : Set (Rotation S)) := by
    rintro x ⟨hu,hx⟩
    rcases loop_cases S hx with rfl|⟨w,rfl⟩
    · exact K.one_mem
    apply Subgroup.subset_closure
    refine ⟨w,(neutral_iff S w).mpr ?_,rfl⟩
    let g : fullGroup S := ⟨_,loop_mem S w.sync⟩
    apply (component_mem S g).mpr
    rw [←SetLike.mem_coe,←e]
    exact hu
  intro x hx
  apply closure_mono hsub
  apply hU.inter_closure
  rw [dense_loops]
  obtain ⟨g,hg,rfl⟩ := hx
  rw [←e] at hg
  exact ⟨hg,g.property⟩

theorem finite_rotations [Nonempty S.J] (hc : ∀ i j, Comm S.d i j) :
    ∃ D : Set (Block S), D.Finite ∧ D ⊆ neutral S (componentLabel S) ∧
      rotationGroup S D = component S := by
  obtain ⟨D,hD,h,e⟩ := generators S hc (componentLabel S)
    (rotation S) (rotation_prod S) (component S) (neutral_iff S)
  refine ⟨D,hD,h,?_⟩
  rw [←dense_component S]
  exact congrArg Subgroup.topologicalClosure e

end ConditionalPowers.OriginalReturnClass
