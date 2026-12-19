import Mathlib.Tactic

/-! A uniform comparison between shifted and centred collision counts
of a finite real-valued family, with arbitrary repetitions. -/

noncomputable section
namespace ConditionalPowers.GPCollisions

open Finset

def mark (p : Prop) : ℝ := by
  classical
  exact if p then 1 else 0

theorem yes {p : Prop} (h : p) : mark p = 1 := by simp [mark,h]
theorem no {p : Prop} (h : ¬ p) : mark p = 0 := by simp [mark,h]
theorem mark_nonneg (p : Prop) : 0 ≤ mark p := by unfold mark; split <;> norm_num
theorem mark_le_one (p : Prop) : mark p ≤ 1 := by unfold mark; split <;> norm_num

theorem mono {p q : Prop} (h : p → q) : mark p ≤ mark q := by
  by_cases hp : p
  · rw [yes hp,yes (h hp)]
  rw [no hp]
  exact mark_nonneg _

variable {ι : Type*} [Fintype ι]

def energy (p : ι → ℝ) : ℝ := ∑ i, ∑ j, mark (|p i - p j| ≤ 100)

theorem energy_nonneg (p : ι → ℝ) : 0 ≤ energy p :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => mark_nonneg _

theorem energy_le (p : ι → ℝ) : energy p ≤ (Fintype.card ι : ℝ)^2 := by
  calc
    energy p ≤ ∑ _ : ι, ∑ _ : ι, (1 : ℝ) :=
      sum_le_sum fun _ _ => sum_le_sum fun _ _ => mark_le_one _
    _ = _ := by simp [sq]

/-- If each row and each column has diameter at most the collision
threshold, each entry can be charged either to its row or to its
column, within the corresponding centred degree. -/
theorem clique (p : ι → ℝ) (E : ι → ι → Prop)
    (left : ∀ i j k, E i j → E i k → |p j - p k| ≤ 100)
    (right : ∀ i j k, E i j → E k j → |p i - p k| ≤ 100) :
    (∑ i, ∑ j, mark (E i j)) ≤ 2 * energy p := by
  classical
  let A (i) := ∑ k, mark (|p i - p k| ≤ 100)
  let R (i) := ∑ k, mark (E i k)
  let C (j) := ∑ k, mark (E k j)
  let F (i j) := if R i ≤ A i then mark (E i j) else 0
  let G (i j) := if C j ≤ A j then mark (E i j) else 0
  have ann (i) : 0 ≤ A i := sum_nonneg fun _ _ => mark_nonneg _
  have point (i j) : mark (E i j) ≤ F i j + G i j := by
    by_cases e : E i j
    · have hR : R i ≤ A j :=
        sum_le_sum fun k _ => mono (left i j k e)
      have hC : C j ≤ A i :=
        sum_le_sum fun k _ => mono (right i j k e)
      unfold F G
      rw [yes e]
      split_ifs <;> linarith
    simp [F,G,no e]
  have rows : (∑ i, ∑ j, F i j) ≤ energy p := by
    apply sum_le_sum
    intro i _
    change (∑ j, F i j) ≤ A i
    by_cases h : R i ≤ A i
    · simp only [F,if_pos h]; exact h
    simpa [F,h] using ann i
  have cols : (∑ i, ∑ j, G i j) ≤ energy p := by
    rw [sum_comm]
    apply sum_le_sum
    intro j _
    change (∑ i, G i j) ≤ A j
    by_cases h : C j ≤ A j
    · simp only [G,if_pos h]; exact h
    simpa [G,h] using ann j
  refine (sum_le_sum fun i _ => sum_le_sum fun j _ => point i j).trans ?_
  simp only [sum_add_distrib]
  linarith

theorem shift (p : ι → ℝ) (s : ℝ) :
    (∑ i, ∑ j, mark (|p i - p j + s| ≤ 100)) ≤ 4 * energy p := by
  let F (i j) := -100 ≤ p i - p j + s ∧ p i - p j + s ≤ 0
  let G (i j) := 0 ≤ p i - p j + s ∧ p i - p j + s ≤ 100
  have lo := clique p F (by unfold F; rintro _ _ _ ⟨_,_⟩ ⟨_,_⟩; rw [abs_le]; constructor <;> linarith)
    (by unfold F; rintro _ _ _ ⟨_,_⟩ ⟨_,_⟩; rw [abs_le]; constructor <;> linarith)
  have hi := clique p G (by unfold G; rintro _ _ _ ⟨_,_⟩ ⟨_,_⟩; rw [abs_le]; constructor <;> linarith)
    (by unfold G; rintro _ _ _ ⟨_,_⟩ ⟨_,_⟩; rw [abs_le]; constructor <;> linarith)
  have point (i j) : mark (|p i - p j + s| ≤ 100) ≤ mark (F i j) + mark (G i j) := by
    by_cases h : |p i - p j + s| ≤ 100
    · obtain ⟨hl,hu⟩ := abs_le.mp h
      rcases le_total (p i - p j + s) 0 with e | e
      · rw [yes (show F i j from ⟨hl,e⟩)]
        exact (mark_le_one _).trans (le_add_of_nonneg_right (mark_nonneg _))
      rw [yes (show G i j from ⟨e,hu⟩)]
      exact (mark_le_one _).trans (le_add_of_nonneg_left (mark_nonneg _))
    rw [no h]
    exact add_nonneg (mark_nonneg _) (mark_nonneg _)
  refine (sum_le_sum fun i _ => sum_le_sum fun j _ => point i j).trans ?_
  simp only [sum_add_distrib]
  linarith

end ConditionalPowers.GPCollisions
