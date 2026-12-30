module
public import CommutingLifts.JetTopBalanced

/-!
# Highest nonzero slices and their degree
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace JetTop

open Finset
open scoped Classical

variable {K : Type*} [AddCommGroup K] {r : ℕ}

/-- A homogeneous array in exactly the slots still present. -/
def Pure (I : Finset ℕ) (d : ℕ) (F : ArrayOf K) : Prop :=
  ∀ a, F a ≠ 0 → ∑ i ∈ I, a i = d

lemma exists_entry {F : ArrayOf K} (hne : F ≠ 0) : ∃ a, F a ≠ 0 := by
  by_contra! h
  exact hne (funext h)

lemma positive_row (h : Shape r) (hh : Antitone h)
    (k : Fin r) (hk : k.val < tall h 0) : 0 < h k :=
  lt_of_not_ge fun hle => not_lt_of_ge (tall_early h hh k 0 hle) hk

lemma Cut.slice {h : Shape r} {I : Finset ℕ} {F : ArrayOf K}
    (hf : Cut h I F) (hh : Antitone h) (hne : F ≠ 0)
    {i : ℕ} (hi : i ∈ I) :
    ∃ k : Fin r, 0 < h k ∧ lower i k.val F ≠ 0 ∧ lower i (k.val+1) F = 0 := by
  have cap := hf.nil hi
  have limit : 0 < tall h 0 := by
    by_contra! e
    simp [show tall h 0 = 0 by omega, hne] at cap
  let ways := (range (tall h 0)).filter fun k => lower i k F ≠ 0
  have first : 0 ∈ ways := by simp [ways, limit, hne]
  let k := ways.max' ⟨0, first⟩
  have inside : k ∈ ways := max'_mem ways _
  have hk : k < tall h 0 := mem_range.mp (mem_filter.mp inside).1
  let u : Fin r := ⟨k, lt_of_lt_of_le hk (tall_bound h 0)⟩
  refine ⟨u, positive_row h hh _ hk, (mem_filter.mp inside).2, ?_⟩
  change lower i (k+1) F = 0
  by_cases large : tall h 0 ≤ k + 1
  · exact lower_more F i cap large
  · by_contra nzero
    have p : k+1 ∈ ways := mem_filter.mpr ⟨mem_range.mpr (by omega), nzero⟩
    have hle : k+1 ≤ k := le_max' ways _ p
    omega

lemma leading_slot {F : ArrayOf K} {i k : ℕ}
    (hv : lower i (k+1) F = 0) (a : Multi)
    (ha : lower i k F a ≠ 0) : a i = 0 := by
  by_contra hf
  let b : Multi := fun j => if j = i then a j - 1 else a j
  have e : a + bump i k = b + bump i (k+1) := by
    funext j
    by_cases hj : j = i
    · subst j
      simp [bump, b]
      omega
    · simp [bump, b, hj]
  apply ha
  change F (a + bump i k) = 0
  rw [e]
  exact congrFun hv b

lemma erase_degree {I : Finset ℕ} {F : ArrayOf K} {d i k : ℕ}
    (hi : i ∈ I) (hw : Pure I d F) (hv : lower i (k+1) F = 0)
    (a : Multi) (ha : lower i k F a ≠ 0) :
    (∑ j ∈ I.erase i, a j) + k = d := by
  have e := hw (a + bump i k) ha
  rw [← sum_erase_add I _ hi] at e
  have other : (∑ j ∈ I.erase i, (a + bump i k) j) = ∑ j ∈ I.erase i, a j := by
    apply sum_congr rfl
    intro j hj
    simp [bump, (mem_erase.mp hj).1]
  rw [other] at e
  simpa [bump, leading_slot hv a ha] using e

lemma erase_pure {I : Finset ℕ} {F : ArrayOf K} {d i k : ℕ}
    (hi : i ∈ I) (hw : Pure I d F) (hv : lower i (k+1) F = 0)
    (hk : lower i k F ≠ 0) :
    k ≤ d ∧ Pure (I.erase i) (d-k) (lower i k F) := by
  constructor
  · obtain ⟨a, ha⟩ := exists_entry hk
    have := erase_degree hi hw hv a ha
    omega
  · intro a ha
    exact Nat.eq_sub_of_add_eq (erase_degree hi hw hv a ha)

end JetTop

end
end CommutingLifts
