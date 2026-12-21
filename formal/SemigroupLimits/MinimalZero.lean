import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Minimal zero sums and reduced words

Zeros may pad shorter words. The only external arithmetic input in the
fourth-moment estimate is the finite dictionary 'Ratios'. We will apply
it to the signed unit set with zero adjoined.
-/

namespace SemigroupLimits

noncomputable section
open Finset
open scoped Classical

variable {J : Type*} [Fintype J] {n : ℕ}

def MinimalZero (x : J → ℤ) (s : Finset J) : Prop :=
  s.Nonempty ∧ (∑ j ∈ s, x j) = 0 ∧
    ∀ t : Finset J, t ⊂ s → t.Nonempty → (∑ j ∈ t, x j) ≠ 0

theorem minimal_through (x : J → ℤ) (h : ∑ j, x j = 0) (k : J) :
    ∃ s, k ∈ s ∧ MinimalZero x s := by
  let F := (univ : Finset J).powerset.filter fun s => k ∈ s ∧ (∑ j ∈ s, x j) = 0
  have hu : univ ∈ F :=
    mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _), mem_univ _, h⟩
  obtain ⟨s, hs, hm⟩ := F.exists_min_image card ⟨_, hu⟩
  obtain ⟨_, hk, hz⟩ := mem_filter.mp hs
  refine ⟨s, hk, ⟨k, hk⟩, hz, ?_⟩
  intro t ht hne ht0
  by_cases hkt : k ∈ t
  · have hmem : t ∈ F := mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), hkt, ht0⟩
    exact (not_lt_of_ge (hm t hmem)) (card_lt_card ht)
  · have hs0 : ∑ j ∈ s \ t, x j = 0 := by rw [sum_sdiff_eq_sub ht.1, hz, ht0, sub_zero]
    have hmem : s \ t ∈ F := mem_filter.mpr
      ⟨mem_powerset.mpr (subset_univ _), mem_sdiff.mpr ⟨hk, hkt⟩, hs0⟩
    exact (not_lt_of_ge (hm _ hmem)) (card_lt_card (sdiff_ssubset ht.1 hne))

omit [Fintype J] in
theorem MinimalZero.no_zero {x : J → ℤ} {s : Finset J} (h : MinimalZero x s)
    {k : J} (hk : k ∈ s) (hx : x k ≠ 0) {j : J} (hj : j ∈ s) : x j ≠ 0 := by
  intro hz
  have hkj : k ≠ j := fun heq => hx (heq.symm ▸ hz)
  have hs : {j} ⊂ s :=
    ⟨singleton_subset_iff.mpr hj, fun h' => hkj (mem_singleton.mp (h' hk))⟩
  exact h.2.2 _ hs (singleton_nonempty j) (by simpa using hz)

/-- A version of minimal-ratio finiteness allowing a padded ambient list.
The number of possible ratios, rather than the lengths of representatives,
enters the quantitative bound. -/
def Ratios (n : ℕ) (S : Set ℤ) (R : Finset ℚ) : Prop :=
  0 ∈ R ∧ ∀ x : Fin n → ℤ, (∀ j, x j ∈ S) →
    ∀ s, MinimalZero x s → ∀ k ∈ s, ∀ j ∈ s, x j ≠ 0 →
      ∃ r ∈ R, (x k : ℚ) = r * (x j : ℚ)

def Reduced (x : J → ℤ) : Prop :=
  ∀ t : Finset J, (∑ j ∈ t, x j) = 0 → ∀ j ∈ t, x j = 0

/-- A word of length n, possibly using the padding letter 0. -/
def Sumset (n : ℕ) (S : Set ℤ) : Set ℤ :=
  {k | ∃ x : Fin n → ℤ, (∀ j, x j ∈ S) ∧ (∑ j, x j) = k}

theorem reduced_word {S : Set ℤ} (hS : 0 ∈ S) {k : ℤ} (hk : k ∈ Sumset n S) :
    ∃ x : Fin n → ℤ, (∀ j, x j ∈ S) ∧ (∑ j, x j) = k ∧ Reduced x := by
  obtain ⟨x, hx, hsum⟩ := hk
  let F := (univ : Finset (Fin n)).powerset.filter fun s => (∑ j ∈ s, x j) = k
  have hu : univ ∈ F := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _), hsum⟩
  obtain ⟨s, hs, hm⟩ := F.exists_min_image card ⟨_, hu⟩
  have hz := (mem_filter.mp hs).2
  let y (j : Fin n) := if j ∈ s then x j else 0
  have hy : ∀ j, y j ∈ S := by
    intro j
    unfold y
    split
    · exact hx _
    · exact hS
  have hy_sum : ∑ j, y j = k := by
    unfold y
    rw [← sum_filter]
    simpa using hz
  refine ⟨y, hy, hy_sum, ?_⟩
  intro t ht j hj
  unfold y at ht ⊢
  rw [← sum_filter] at ht
  by_cases hjs : j ∈ s
  · have ht' : t.filter (· ∈ s) ⊆ s := fun _ h => (mem_filter.mp h).2
    have hne : (t.filter (· ∈ s)).Nonempty := ⟨j, mem_filter.mpr ⟨hj, hjs⟩⟩
    have hmem : s \ t.filter (· ∈ s) ∈ F := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), ?_⟩
      rw [sum_sdiff_eq_sub ht', ht, sub_zero, hz]
    exact ((not_lt_of_ge (hm _ hmem)) (card_lt_card (sdiff_ssubset ht' hne))).elim
  · exact if_neg hjs

end
end SemigroupLimits
