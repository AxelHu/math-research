import ConditionalPowers.StoppedAtomicMixture
import Mathlib.Tactic
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace ConditionalPowers.StoppedActiveCells
open StoppedCellWeights StoppedDoubleDeletion StoppedAtomicMixture
variable {I J X V : Type*} [Fintype I] [DecidableEq J] [MeasurableSpace X] [MeasurableSpace V]

def active (label : I→J) (h : I→ℝ) (j : J) : Finset I := by
  classical
  exact Finset.univ.filter fun i=>label i=j ∧ h i≠0

theorem mem {label : I→J} {h : I→ℝ} {j : J} {i : I} : i∈active label h j ↔ label i=j ∧ h i≠0 := by
  classical
  simp [active]

theorem supported (label : I→J) (p h : I→ℝ) (j : J) (τ : Measure X) (F : I→X→V) :
    mixture (kept label p h j) τ F =
      mixture (fun w : active label h j=>kept label p h j w) τ (fun w x=>F w.val x) := by
  classical
  let H := fun i=>ENNReal.ofReal (kept label p h j i) • τ.map (F i)
  change (∑ i,H i)=(∑ w : active label h j,H w.val)
  rw [Finset.sum_coe_sort]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro i _ hni
  change ENNReal.ofReal (kept label p h j i) • τ.map (F i) = 0

  have he : ¬(label i=j ∧ h i≠0) := fun H=>hni (mem.mpr H)
  by_cases e : label i=j
  · have hz : h i=0 := by_contra fun hz=>he ⟨e,hz⟩
    simp [kept,e,hz]
  · simp [kept,e]

theorem mass_le_one (label : I→J) (p h : I→ℝ) (hp : ∀ i,0≤p i) (hh : ∀ i,0≤h i)
    (hle : ∀ i,h i≤p i) (j : J) : (∑ w : active label h j,kept label p h j w)≤1 := by
  classical
  rw [Finset.sum_coe_sort]
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _=> kept_nonneg label p h hp hh _ _)).trans
    (kept_le_one label p h hp hh hle j)

#print axioms supported
end ConditionalPowers.StoppedActiveCells
