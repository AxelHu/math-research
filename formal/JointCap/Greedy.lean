import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Max
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Tauto

/-! Whole-prefix selection from a cost for finite unions.
The target family may be infinite. -/

noncomputable section

open Finset

namespace JointCap

variable {I T : Type*} [Fintype I] [DecidableEq I]

omit [Fintype I] in
/-- A finite union of k tests has weight at most D + kB. -/
def UnionCost (w : I → ℝ) (A : T → Finset I) (D B : ℝ) : Prop :=
  ∀ t : Finset T, ∑ i ∈ t.biUnion A, w i ≤ D + B * t.card

theorem greedy {w : I → ℝ} {A : T → Finset I} {D B : ℝ}
    (hB : 0 ≤ B) (h : UnionCost w A D B) :
    ∃ keep : Finset I, (∑ i ∈ univ \ keep, w i) ≤ 2 * D ∧
      ∀ a, ∑ i ∈ keep ∩ A a, w i ≤ 2 * B := by
  classical
  let gain (s : Finset I) := ∑ i ∈ s, w i
  let good (s : Finset I) := ∃ t : Finset T, t.biUnion A = s ∧ 2 * B * t.card ≤ gain s
  let choices := (univ : Finset I).powerset.filter good
  have hn : choices.Nonempty := by
    refine ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), ∅, ?_, ?_⟩⟩
    · simp
    · simp [gain]
  obtain ⟨s, hs, hmax⟩ := exists_max_image choices gain hn
  obtain ⟨t, ht, ht'⟩ := (mem_filter.mp hs).2
  have hcost : gain s ≤ D + B * t.card := by
    rw [← ht]
    exact h t
  refine ⟨univ \ s, ?_, ?_⟩
  · have he : univ \ (univ \ s) = s := by ext; simp
    rw [he]
    change gain s ≤ _
    linarith
  intro a
  let added := (univ \ s) ∩ A a
  by_contra! hb
  have step : gain s + 2 * B < gain (s ∪ added) := by
    have hd : Disjoint s added := by
      rw [disjoint_left]
      exact fun _ hi ha => (mem_sdiff.mp (mem_inter.mp ha).1).2 hi
    unfold gain
    rw [sum_union hd]
    exact add_lt_add_right hb _
  have hnew : s ∪ added ∈ choices := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), insert a t, ?_, ?_⟩
    · rw [biUnion_insert, ht]
      ext i
      simp [added]
      tauto
    · have hcard : ((insert a t).card : ℝ) ≤ (t.card : ℝ) + 1 := by
        exact_mod_cast card_insert_le a t
      linarith [mul_le_mul_of_nonneg_left hcard (show 0 ≤ 2*B by linarith)]
  linarith [hmax _ hnew]

end JointCap
