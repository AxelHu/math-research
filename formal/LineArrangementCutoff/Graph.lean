import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-! An exchange family of simple graphs, specified by finite neighbor sets. -/
open Finset

namespace LineArrangementCutoff

abbrev Graph (ι : Type*) := ι → Finset ι

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def lows (g : Graph ι) : Finset ι := univ.filter fun i => (g i).card = 2

omit [DecidableEq ι] in
@[simp] theorem mem_lows {g : Graph ι} {i : ι} : i ∈ lows g ↔ (g i).card = 2 := by
  simp [lows]

/-- The ordinary edge exchange removes iv and inserts ih. -/
structure Exchange (g g' : Graph ι) (i h v : ι) : Prop where
  remove : v ∈ g i
  at_source : g' i = insert h ((g i).erase v)
  at_target : g' h = insert i (g h)
  at_old : g' v = (g v).erase i
  away : ∀ j, j ≠ i → j ≠ h → j ≠ v → g' j = g j

/-- At a vertex carrying a positive label, the corrected degree is at
least three. Using integers keeps the degree sum exact. -/
structure Valid (a : ι → ℕ) (g : Graph ι) : Prop where
  loopless : ∀ i, i ∉ g i
  symm : ∀ i j, i ∈ g j → j ∈ g i
  lower : ∀ i, 2 ≤ (g i).card
  positive : ∀ i, 0 < a i → 3 + 2 * a i ≤ (g i).card
  total : (∑ i, ((g i).card - 2 * (a i : ℤ))) = 3 * (Fintype.card ι : ℤ) - 3

structure Family (a : ι → ℕ) (P : Graph ι → Prop) : Prop where
  nonempty : ∃ g, P g
  valid : ∀ {g}, P g → Valid a g
  swap : ∀ {g i h}, P g → i ∈ lows g → i ≠ h → h ∉ g i →
    ∃ g' v, P g' ∧ Exchange g g' i h v

namespace Valid

variable {a : ι → ℕ} {g : Graph ι}

omit [DecidableEq ι] in
theorem empty (hg : Valid a g) {i : ι} (hi : i ∈ lows g) : a i = 0 := by
  have h := hg.positive i
  rw [mem_lows] at hi
  omega

omit [DecidableEq ι] in
theorem high (hg : Valid a g) {i : ι} (hi : i ∉ lows g) :
    3 + 2 * a i ≤ (g i).card := by
  have h := hg.positive i
  have hl := hg.lower i
  rw [mem_lows] at hi
  omega

/-- Total excess of corrected degrees over three at the high vertices. -/
theorem budget (hg : Valid a g) :
    (∑ i, ((if i ∈ lows g then (1 : ℤ) else 0) +
      (((g i).card : ℤ) - 2 * a i) - 3)) = (lows g).card - (3 : ℤ) := by
  have hsum : (∑ i, if i ∈ lows g then (1 : ℤ) else 0) = (lows g).card := by
    rw [← sum_filter]
    simp [lows]
  rw [sum_sub_distrib, sum_add_distrib, hsum, hg.total, sum_const, card_univ,
    nsmul_eq_mul]
  omega

theorem excess_nonneg (hg : Valid a g) (i : ι) :
    0 ≤ (if i ∈ lows g then (1 : ℤ) else 0) + ((g i).card - 2 * (a i : ℤ)) - 3 := by
  split
  next h =>
    have he := hg.empty h
    rw [mem_lows] at h
    omega
  next h =>
    have hh := hg.high h
    omega

theorem three_lows (hg : Valid a g) : 3 ≤ (lows g).card := by
  have h := sum_nonneg (s := (univ : Finset ι)) fun i _ => hg.excess_nonneg i
  rw [hg.budget] at h
  omega

theorem empty_bound (hg : Valid a g) {h : ι} (ha : a h = 0) :
    (g h).card ≤ (lows g).card := by
  have hs := single_le_sum (s := (univ : Finset ι))
    (fun i _ => hg.excess_nonneg i) (mem_univ h)
  rw [hg.budget] at hs
  split at hs <;> omega

/-- A high target with a high neighbor cannot already meet every low. -/
theorem missing (hg : Valid a g) {h : ι} (ha : a h = 0)
    (hh : h ∉ lows g) (ho : ¬ g h ⊆ lows g) :
    ∃ i ∈ lows g, i ≠ h ∧ h ∉ g i := by
  have hn : ¬ lows g ⊆ g h := by
    intro hs
    exact ho (eq_of_subset_of_card_le hs (hg.empty_bound ha)).symm.subset
  obtain ⟨i, hi, hne⟩ := not_subset.mp hn
  exact ⟨i, hi, ne_of_mem_of_not_mem hi hh, fun hm => hne (hg.symm h i hm)⟩

end Valid
end LineArrangementCutoff
