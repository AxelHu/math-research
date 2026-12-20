import PriorityChains.Branch
import ThreeIndicators.HigherPriority

/-!
After a first choice, the remaining allocation can be extended by
all points available to that choice. The new and old sets are disjoint.
-/

noncomputable section
namespace PriorityChains
open Finset MeasureTheory ThreeIndicators.Priority

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
variable {μ : Measure Ω} {T : ι → Set Ω} {h : ι → ℝ} {D : ℝ} {S : Finset ι}

def charges (μ : Measure Ω) (T : ι → Set Ω) (h : ι → ℝ) (S : Finset ι) (D : ℝ) :=
  ∀ E : ι → Set Ω, (∀ i, MeasurableSet (E i)) →
    (∀ i, E i ⊆ available T (i,S)) →
    Pairwise (fun i j => Disjoint (E i) (E j)) →
    ∑ i ∈ S, h i * (μ.real (E i))^2 ≤ D

omit [DecidableEq ι] in
theorem charges.nonnegative (hd : charges μ T h S D) : 0 ≤ D := by
  have h₀ := hd (fun _ => ∅) (fun _ => MeasurableSet.empty)
    (fun _ => Set.empty_subset _) (fun _ _ _ => Set.disjoint_left.mpr (fun _ h _ => h))
  simpa using h₀

theorem charges.after (hd : charges μ T h S D) (hT : ∀ i, MeasurableSet (T i))
    {i : ι} (hi : i ∈ S) :
    charges μ T h (S.erase i) (D-h i*(μ.real (available T (i,S)))^2) := by
  intro E hE hs hp
  let F := fun j => if j=i then available T (i,S) else E j
  have hF (j : ι) : MeasurableSet (F j) := by
    dsimp only [F]
    split
    · exact available_measurable hT _
    · exact hE j
  have hF' (j : ι) : F j ⊆ available T (j,S) := by
    by_cases hji : j=i
    · simp [F,hji]
    rw [show F j = E j by simp [F,hji]]
    intro ω hω
    exact ⟨(hs j hω).1,(hs j hω).2.trans (erase_subset i S)⟩
  have hd' (j : ι) : Disjoint (available T (i,S)) (E j) := by
    apply Set.disjoint_left.mpr
    intro ω hω he
    exact (mem_erase.mp ((hs j he).2 hω.1)).1 rfl
  have hF'' : Pairwise (fun i j => Disjoint (F i) (F j)) := by
    intro j k hjk
    by_cases hji : j=i
    · subst j
      simpa [F,Ne.symm hjk] using hd' k
    by_cases hki : k=i
    · subst k
      simpa [F,hji] using (hd' j).symm
    simpa [F,hji,hki] using hp hjk
  have hc := hd F hF hF' hF''
  have he : ∑ j ∈ S.erase i, h j * (μ.real (F j))^2 =
      ∑ j ∈ S.erase i, h j * (μ.real (E j))^2 := by
    apply sum_congr rfl
    intro j hj
    simp [F,(mem_erase.mp hj).1]
  rw [← sum_erase_add _ _ hi,he,show F i = available T (i,S) by simp [F]] at hc
  exact le_sub_iff_add_le.mpr hc

omit [DecidableEq ι] in
theorem root_charges [IsFiniteMeasure μ] (hh : ∀ i, 0 < h i) :
    charges μ T h univ (sSup (costs μ 2 h T)) := by
  intro E he hs hp
  have h₁ : ∀ i, E i ⊆ T i := fun i ω hω => (mem_active i ω).mp (hs i hω).1
  apply le_csSup (costs_bounded μ T hh (by norm_num : (0:ℝ) < 2))
  refine ⟨E,he,h₁,hp,?_⟩
  norm_num [spend,Real.rpow_two]

end PriorityChains
