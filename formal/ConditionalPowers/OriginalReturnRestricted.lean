import ConditionalPowers.OriginalReturnDense
import ConditionalPowers.OriginalReturnFamilies

/-! Existence of the restricted families used in the variational formula.
A fixed finite augmentation enforces density of the component rotations,
spanning, and the clock condition simultaneously. -/

noncomputable section
open Set
namespace ConditionalPowers.OriginalReturnProducts.Sources
open OriginalReturnClass OriginalReturnWords ResonantClocks.Resonance
open scoped OriginalRotationTopology

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (S : Sources F)

def labels : S.Labels where
  Q i := Components (S.arm i)
  read i := componentLabel (S.arm i)

def Admissible (B : S.Family S.labels) : Prop :=
  ∀ i, rotationGroup (S.arm i) (range (B.word i)) = component (S.arm i)

theorem restricted (D : ∀ i, Set (Block (S.arm i))) (fin : ∀ i, (D i).Finite)
    (ok : ∀ i, D i ⊆ neutral (S.arm i) (componentLabel (S.arm i))) :
    ∃ B : S.Family S.labels, S.Admissible B ∧ ∀ i, D i ⊆ range (B.word i) := by
  choose T ht ho he using fun i => finite_rotations (S.arm i) (S.classwise i)
  obtain ⟨B,hB⟩ := S.enlarge S.labels (fun i => D i ∪ T i)
    (fun i => (fin i).union (ht i)) (fun i => union_subset (ok i) (ho i))
  refine ⟨B,?_,fun i => subset_union_left.trans (hB i)⟩
  intro i
  apply le_antisymm
  · exact (rotationGroup_mono _ (B.ok i)).trans_eq (dense_component (S.arm i))
  · exact (he i).symm.trans_le (rotationGroup_mono _ (subset_union_right.trans (hB i)))

theorem exists_restricted : ∃ B : S.Family S.labels, S.Admissible B := by
  obtain ⟨B,h,_⟩ := S.restricted (fun _ => ∅) (fun _ => finite_empty) (fun _ => empty_subset _)
  exact ⟨B,h⟩

end ConditionalPowers.OriginalReturnProducts.Sources
