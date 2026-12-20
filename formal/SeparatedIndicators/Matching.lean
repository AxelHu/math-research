import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Linarith

/-!
Use the two colors of the path to realize all required edge marginals
simultaneously. The construction works for any bipartite conflict relation.
-/

noncomputable section
namespace SeparatedIndicators
open Finset MeasureTheory

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def slot (color : ι → Bool) (θ : ι → ℝ) (i : ι) :=
  if color i then Set.Ico (0:ℝ) (θ i) else Set.Ico (1-θ i) 1

def cell (color : ι → Bool) (θ : ι → ℝ) (S : Finset ι) :=
  Set.Ico (0:ℝ) 1 ∩ ⋂ i, if i ∈ S then slot color θ i else (slot color θ i)ᶜ

def mixture (color : ι → Bool) (θ : ι → ℝ) (S : Finset ι) :=
  volume.real (cell color θ S)

variable {color : ι → Bool} {θ : ι → ℝ}

omit [Fintype ι] in
theorem mem_cell {S : Finset ι} {x : ℝ} :
    x ∈ cell color θ S ↔ x ∈ Set.Ico (0:ℝ) 1 ∧ ∀ i, (x ∈ slot color θ i ↔ i ∈ S) := by
  rw [cell,Set.mem_inter_iff,Set.mem_iInter]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro i
  by_cases hi : i ∈ S <;> simp [hi]

theorem cell_measurable (S : Finset ι) : MeasurableSet (cell color θ S) := by
  apply measurableSet_Ico.inter
  apply MeasurableSet.iInter
  intro i
  have hv : MeasurableSet (slot color θ i) := by
    unfold slot
    split <;> exact measurableSet_Ico
  split
  · exact hv
  · exact hv.compl

omit [Fintype ι] in
theorem cell_disjoint {S T : Finset ι} (h : S ≠ T) :
    Disjoint (cell color θ S) (cell color θ T) := by
  apply Set.disjoint_left.mpr
  intro x hs ht
  apply h
  ext i
  exact ((mem_cell.mp hs).2 i).symm.trans ((mem_cell.mp ht).2 i)

theorem cell_sum (C : Finset (Finset ι)) :
    ∑ S ∈ C, mixture color θ S = volume.real (⋃ S ∈ C, cell color θ S) := by
  symm
  apply measureReal_biUnion_finset
  · intro S _ T _ h
    exact cell_disjoint h
  · exact fun S _ => cell_measurable S
  · intro S _
    apply ne_of_lt
    refine lt_of_le_of_lt (measure_mono (Set.inter_subset_left :
      cell color θ S ⊆ Set.Ico (0:ℝ) 1)) ?_
    rw [Real.volume_Ico]
    exact ENNReal.ofReal_lt_top

theorem cell_exists {x : ℝ} (hx : x ∈ Set.Ico (0:ℝ) 1) :
    ∃ S, x ∈ cell color θ S := by
  classical
  refine ⟨univ.filter (fun i => x ∈ slot color θ i),mem_cell.mpr ⟨hx,?_⟩⟩
  intro i
  simp

theorem mixture_sum (color : ι → Bool) (θ : ι → ℝ) :
    ∑ S, mixture color θ S = 1 := by
  have he : (⋃ S ∈ (univ : Finset (Finset ι)), cell color θ S) = Set.Ico (0:ℝ) 1 := by
    ext x
    simp only [Set.mem_iUnion,mem_univ,exists_true_left]
    exact ⟨fun ⟨_,hs⟩ => (mem_cell.mp hs).1,cell_exists⟩
  rw [cell_sum,he,Real.volume_real_Ico_of_le zero_le_one,sub_zero]

theorem marginal (hθ : ∀ i, 0 ≤ θ i) (hu : ∀ i, θ i ≤ 1) (i : ι) :
    ∑ S, (if i ∈ S then mixture color θ S else 0) = θ i := by
  let C := (univ : Finset (Finset ι)).filter (fun S => i ∈ S)
  have ht : slot color θ i ⊆ Set.Ico (0:ℝ) 1 := by
    unfold slot
    split
    · exact Set.Ico_subset_Ico le_rfl (hu i)
    · exact Set.Ico_subset_Ico (sub_nonneg.mpr (hu i)) le_rfl
  have he : (⋃ S ∈ C, cell color θ S) = slot color θ i := by
    ext x
    simp only [Set.mem_iUnion,C,mem_filter,mem_univ,true_and]
    constructor
    · exact fun ⟨S,hi,hs⟩ => ((mem_cell.mp hs).2 i).mpr hi
    · intro hx
      obtain ⟨S,hs⟩ := cell_exists (color := color) (θ := θ) (ht hx)
      exact ⟨S,((mem_cell.mp hs).2 i).mp hx,hs⟩
  rw [← sum_filter,cell_sum,he,slot]
  split
  · rw [Real.volume_real_Ico_of_le (hθ i),sub_zero]
  · rw [Real.volume_real_Ico_of_le (sub_le_self _ (hθ i))]
    ring

omit [Fintype ι] in
theorem no_conflict {i j : ι} (hc : color i ≠ color j) (ht : θ i+θ j ≤ 1)
    {S : Finset ι} (hi : i ∈ S) (hj : j ∈ S) : mixture color θ S = 0 := by
  have he : cell color θ S = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro x hx
    have ha := ((mem_cell.mp hx).2 i).mpr hi
    have hb := ((mem_cell.mp hx).2 j).mpr hj
    cases hi' : color i <;> cases hj' : color j <;>
      simp [slot,hi',hj'] at ha hb hc <;> linarith
  rw [mixture,he,measureReal_empty]

end SeparatedIndicators
