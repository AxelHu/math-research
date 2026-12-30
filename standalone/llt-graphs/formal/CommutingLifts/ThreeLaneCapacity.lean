module
public import CommutingLifts.ThreeLaneTriples

/-!
# A three-colour deletion is characterized by two pairs of coordinate bounds
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace ThreeLane

open Finset
open scoped Classical

namespace Roots

variable {D C : Load} {K : Finset Color} {k e : ℕ}

def allows (D C : Load) (i : Color) : Prop :=
  ∀ j, D j ≤ C j + if j = i then 1 else 0

def eligible (K : Finset Color) (D C : Load) :=
  (common K D).filter (allows D C)

theorem mem_eligible {i : Color} :
    i ∈ eligible K D C ↔ (i ∈ K ∧ 0 < D i) ∧ allows D C i := by
  simp [eligible, common]

/-- For k=0, the second comparison is the bound on the two coordinates
complementary to i. For k>0 there can be no excess at all. -/
structure Box (K : Finset Color) (D C : Load) (k e : ℕ) : Prop extends Bound K D k where
  ceiling : ∀ i, D i ≤ C i + (if k = 0 then bit K i else 0)
  complement : k = 0 → ∀ i, C i ≤ D i + e

theorem sum_le_of_allows {c : Color} (h : allows D C c) : size D ≤ size C + 1 := by
  have h₀ := h 0
  have h₁ := h 1
  have h₂ := h 2
  rw [sum3, sum3]
  fin_cases c <;> simp_all <;> omega

theorem many_fit (h : 1 < #(eligible K D C)) (j : Color) : D j ≤ C j := by
  obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp h
  by_cases hja : j = a
  · have hjb : j ≠ b := by rwa [hja]
    simpa [hjb] using (mem_eligible.mp hb).2 j
  · simpa [hja] using (mem_eligible.mp ha).2 j

theorem to_box (he : size D + e = size C + 1)
    (h : k < #(eligible K D C)) : Box K D C k e := by
  have sub : eligible K D C ⊆ common K D := filter_subset _ _
  obtain ⟨a, ha⟩ := card_pos.mp (Nat.zero_lt_of_lt h)
  obtain ⟨⟨hak, _⟩, ha'⟩ := mem_eligible.mp ha
  refine ⟨direct (h.trans_le (card_le_card sub)), ?_, ?_⟩
  · intro i
    by_cases hk : k = 0
    · by_cases hi : i = a
      · simpa [hk, hi, bit, hak] using ha' a
      · have hu : D i ≤ C i := by simpa [hi] using ha' i
        omega
    · simpa [hk] using many_fit (K := K) (D := D) (C := C) (by omega) i
  · intro _ i
    have h₀ := ha' 0
    have h₁ := ha' 1
    have h₂ := ha' 2
    rw [sum3, sum3] at he
    fin_cases a <;> fin_cases i <;> simp_all <;> omega

theorem from_box (he : size D + e = size C + 1)
    (h : Box K D C k e) : k < #(eligible K D C) := by
  by_cases hd : ∀ i, D i ≤ C i
  · have hs : common K D ⊆ eligible K D C := by
      intro i hi
      refine mem_filter.mpr ⟨hi, fun j => ?_⟩
      have := hd j
      omega
    exact (converse h.toBound).trans_le (card_le_card hs)
  obtain ⟨a, hna⟩ := not_forall.mp hd
  have ha : C a < D a := Nat.lt_of_not_ge hna
  have hc := h.ceiling a
  have hk : k = 0 := by
    by_contra hne
    simp [hne] at hc
    omega
  have hak : a ∈ K := by
    by_contra hn
    simp [hk, bit, hn] at hc
    omega
  rw [hk, card_pos]
  refine ⟨a, mem_eligible.mpr ⟨⟨hak, by omega⟩, fun i => ?_⟩⟩
  by_cases hia : i = a
  · simpa [hk, bit, hak, hia] using hc
  · obtain ⟨u, hiu, hau⟩ := third hia
    rw [other_sum D hia hiu hau, other_sum C hia hiu hau] at he
    have := h.complement hk u
    omega

theorem capacity_iff (he : size D + e = size C + 1) :
    k < #(eligible K D C) ↔ Box K D C k e := ⟨to_box he, from_box he⟩

end Roots

end ThreeLane

end
end CommutingLifts
