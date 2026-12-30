module
public import CommutingLifts.JetTopProfile
public import CommutingLifts.JetTopOperators

/-!
# Ballot leading words on subsets of an ordered alphabet
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace JetTop

open Finset
open scoped Classical

variable {r : ℕ}

def counts (r : ℕ) (I : Finset ℕ) (a : Multi) : Shape r := fun p =>
  ∑ j ∈ I, if a j = p.val then 1 else 0

/-- A word in row numbers, with the ballot test at every prefix. -/
def Standard (h : Shape r) (I : Finset ℕ) (a : Multi) : Prop :=
  (∀ j ∈ I, a j < r) ∧ counts r I a = h ∧
    ∀ t, Antitone (counts r (I.filter (· ≤ t)) a)

lemma standard_empty {h : Shape r} (hz : (∑ i, h i) = 0) (a : Multi) :
    Standard h ∅ a := by
  have h0 : ∀ i, h i = 0 := fun i => by
    have l := single_le_sum (f := h) (fun _ _ => Nat.zero_le _) (mem_univ i)
    omega
  refine ⟨by simp, ?_, ?_⟩
  · funext p
    simp [counts, h0]
  · intro t i j _
    simp [counts]

lemma counts_agree (r : ℕ) (I : Finset ℕ) {a b : Multi}
    (he : ∀ j ∈ I, a j = b j) : counts r I a = counts r I b := by
  funext p
  apply sum_congr rfl
  intro j hj
  rw [he j hj]

theorem standard_insert {h : Shape r} {I : Finset ℕ} {a : Multi} {i : ℕ}
    (hi : i ∈ I) (hlast : ∀ j ∈ I, j ≤ i)
    (hh : Antitone h) (k : Fin r) (hp : 0 < h k)
    (ha : a i = 0) (hs : Standard (trim h k) (I.erase i) a) :
    Standard h I (a + bump i k.val) := by
  let b := a + bump i k.val
  have agree : ∀ j ∈ I.erase i, b j = a j := by
    intro j hj
    simp [b, bump, (mem_erase.mp hj).1]
  have bi : b i = k.val := by simp [b, bump, ha]
  have ec : counts r I b = h := by
    funext p
    rw [show counts r I b p = counts r (I.erase i) b p +
        (if b i = p.val then 1 else 0) from (sum_erase_add I _ hi).symm,
        counts_agree r _ agree, hs.2.1, bi]
    by_cases e : p = k
    · subst p
      simp [trim, Nat.sub_add_cancel hp]
    · have hne : k.val ≠ p.val := fun he => e (Fin.ext he.symm)
      simp [trim, e, hne]
  refine ⟨?_, ec, ?_⟩
  · intro j hj
    change b j < r
    by_cases e : j = i
    · rw [e, bi]
      exact k.isLt
    · have hj' := mem_erase.mpr ⟨e, hj⟩
      rw [agree j hj']
      exact hs.1 j hj'
  · intro t
    change Antitone (counts r (I.filter (· ≤ t)) b)
    by_cases e : i ≤ t
    · rw [filter_true_of_mem (fun j hj => le_trans (hlast j hj) e), ec]
      exact hh
    · have eq : I.filter (· ≤ t) = (I.erase i).filter (· ≤ t) := by
        ext j
        simp only [mem_filter, mem_erase]
        constructor
        · rintro ⟨hj, hjt⟩
          exact ⟨⟨by omega, hj⟩, hjt⟩
        · exact fun h => ⟨h.1.2, h.2⟩
      rw [eq, counts_agree r _ (a := b) (b := a) (fun j hj => agree j (mem_filter.mp hj).1)]
      exact hs.2.2 t

end JetTop

end
end CommutingLifts
