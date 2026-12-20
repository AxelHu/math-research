import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Tactic.Linarith

/-! Counting active starting positions in sliding windows. The label
calculation retains the part of p coprime to q. -/

namespace EntropyTangents

open Finset

def active (s : Finset ℕ) (k : ℕ) : Finset ℕ :=
  s.filter fun j => k < (s.filter fun i => j ≤ i).card

/-- At most k visits have at most k visits remaining, counting themselves. -/
theorem active_count (s : Finset ℕ) (k : ℕ) :
    s.card - k ≤ (active s k).card := by
  let bad := s \ active s k
  have hb : bad.card ≤ k := by
    by_cases he : bad.Nonempty
    · let m := bad.min' he
      have hm : m ∈ bad := min'_mem bad he
      have hms := (mem_sdiff.mp hm).1
      have hma := (mem_sdiff.mp hm).2
      have hc : (s.filter fun i => m ≤ i).card ≤ k :=
        le_of_not_gt (fun hh => hma (mem_filter.mpr ⟨hms, hh⟩))
      refine (card_le_card ?_).trans hc
      intro i hi
      exact mem_filter.mpr ⟨(mem_sdiff.mp hi).1, min'_le bad i hi⟩
    · simp [not_nonempty_iff_eq_empty.mp he]
  have hid : bad.card + (active s k).card = s.card :=
    card_sdiff_add_card_eq_card (filter_subset _ _)
  omega

/-- Each active visit is the start of a new length J window with
more than k visits. No assumption on the continuation is needed. -/
theorem active_shift {s : Finset ℕ} {k j J : ℕ} (hs : s ⊆ range J)
    (hj : j ∈ active s k) {v : Finset ℕ} (hv : s ⊆ v) :
    k < ((range J).filter fun i => j + i ∈ v).card := by
  have hn := (mem_filter.mp hj).2
  refine lt_of_lt_of_le hn (card_le_card_of_injOn (fun i => i-j) ?_ ?_)
  · intro i hi
    obtain ⟨his, hji⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_range.mpr
      ((Nat.sub_le _ _).trans_lt (mem_range.mp (hs his))),
      (Nat.add_sub_of_le hji).symm ▸ hv his⟩
  · intro i hi i' hi' he
    have ha := (mem_filter.mp hi).2
    have hb := (mem_filter.mp hi').2
    dsimp at he
    omega

/-- A discrepancy modulo the coprime part never vanishes on the q-orbit. -/
theorem label_persistence {p₀ p₁ q r r' : ℕ}
    (hc : Nat.Coprime p₀ q) (hr : ¬ r ≡ r' [MOD p₀]) (j : ℕ) :
    ¬ q^j * r ≡ q^j * r' [MOD p₀ * p₁] := by
  intro he
  exact hr ((he.of_dvd (dvd_mul_right _ _)).cancel_left_of_coprime (hc.pow_right j))

/-- If every visit counted for the first candidate forces a displaced
visit for the second, the two thresholds cannot both hold. -/
theorem exclusive {p₀ p₁ q r r' k : ℕ} (hc : Nat.Coprime p₀ q)
    {visits shifted : Finset ℕ}
    (h₁ : k < visits.card) (h₂ : shifted.card ≤ k)
    (hd : ∀ j ∈ visits, ¬ q^j * r ≡ q^j * r' [MOD p₀ * p₁] → j ∈ shifted) :
    r ≡ r' [MOD p₀] := by
  by_contra hr
  have hs : visits ⊆ shifted := fun j hj => hd j hj (label_persistence hc hr j)
  exact h₁.not_ge ((card_le_card hs).trans h₂)

/-- A residue class of possible labels modulo p₀ contains at most p₁ labels. -/
theorem label_cap {p₀ p₁ : ℕ} (hp : 0 < p₀) {s : Finset ℕ}
    (hs : s ⊆ range (p₀*p₁))
    (he : ∀ i ∈ s, ∀ j ∈ s, i ≡ j [MOD p₀]) :
    s.card ≤ p₁ := by
  have hm : Set.MapsTo (fun i => i / p₀) (↑s : Set ℕ) ↑(range p₁) := by
    intro i hi
    apply mem_range.mpr
    apply (Nat.div_lt_iff_lt_mul hp).mpr
    rw [mul_comm]
    exact mem_range.mp (hs hi)
  have hi : Set.InjOn (fun i => i / p₀) (↑s : Set ℕ) := by
    intro i hu j hv h
    exact (Nat.ext_div_modEq_iff p₀ i j).mpr ⟨h, he i hu j hv⟩
  simpa using card_le_card_of_injOn _ hm hi

end EntropyTangents
