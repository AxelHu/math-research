import PlaneDiagonals.Reduction

/-! Recover the zero labels, a specified universal vertex and every
graph of the relevant type on the outside vertices. -/
open Finset LineArrangementCutoff

namespace PlaneDiagonals

variable {ι : Type*} [DecidableEq ι] [Fintype ι]
variable {a : ι → ℕ} {P : Graph ι → Prop} {g : Graph ι} {s : ℕ}

def Center (g : Graph ι) (c : ι) : Prop := ∀ i, i ≠ c → c ∈ g i

def Shape (s : ℕ) (g : Graph ι) (c : ι) : Prop :=
  (∀ i, i ∉ g i) ∧ (∀ i j, i ∈ g j → j ∈ g i) ∧ Center g c ∧
  (∀ i, i ≠ c → (g i).card + 1 = s)

def Size (s e : ℕ) : Prop := s = 2 ∨ s = 3 ∧ ∃ n, e = 2 * n + 3

theorem Rules.support (R : Rules s a P)
    (T : Total a P (s * (Fintype.card ι : ℤ) - s)) (hs : Size s (Fintype.card ι)) :
    (∀ i, a i = 0) ∧
    (∀ g c, Shape s g c → P g) := by
  rcases hs with rfl | ⟨rfl, n, hn⟩
  · push_cast at T
    obtain ⟨hz, hstar⟩ := R.stars T
    refine ⟨hz, ?_⟩
    · rintro g c ⟨hl, symm, hc, hd⟩
      obtain ⟨y, hy, L, U⟩ := hstar c
      have he : y = g := by
        funext i
        by_cases hi : i = c
        · subst i
          ext j
          constructor
          · intro hj
            exact symm _ _ (hc _ (ne_of_mem_of_not_mem hj (R.loopless hy c)))
          intro hj
          exact U j (ne_of_mem_of_not_mem hj (hl c))
        rw [L i (U i hi)]
        apply eq_of_subset_of_card_le (singleton_subset_iff.mpr (hc i hi))
        rw [card_singleton]
        have := hd i hi
        omega
      exact he ▸ hy
  · push_cast at T
    have fam := R.three T
    refine ⟨fam.labels_zero n hn, ?_⟩
    rintro g c ⟨hl, symm, hc, hd⟩
    exact fam.matched n hn (c := c) ⟨hl, symm, hc, fun i hi => by have := hd i hi; omega⟩

end PlaneDiagonals
