import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-! Counting the points in a family of reduced secant divisors. -/
open Finset

namespace SecantCompletions

variable {ι : Type*} [DecidableEq ι]

/-- If each a-set is used at most once, count all its occurrences by
disjoint union. The ambient set can be larger than the actual support. -/
theorem count_faces (C : Finset (Finset ι)) (S : Finset ι) (a : ℕ)
    (hsize : ∀ E ∈ C, E.card = a + 1)
    (hsub : ∀ E ∈ C, E ⊆ S)
    (hunique : ∀ E ∈ C, ∀ F ∈ C, E ≠ F → (E ∩ F).card < a) :
    C.card * (a + 1) ≤ S.card.choose a := by
  have hdis : (C : Set (Finset ι)).PairwiseDisjoint (powersetCard a) := by
    intro E hE F hF hne
    apply disjoint_left.mpr
    intro X hXE hXF
    obtain ⟨hxe, he⟩ := mem_powersetCard.mp hXE
    have hxf := (mem_powersetCard.mp hXF).1
    have hle := card_le_card (subset_inter hxe hxf)
    exact (not_lt_of_ge (he ▸ hle)) (hunique E hE F hF hne)
  have hu : C.biUnion (powersetCard a) ⊆ powersetCard a S := by
    intro X hX
    obtain ⟨E, hE, hXE⟩ := mem_biUnion.mp hX
    obtain ⟨hxe, he⟩ := mem_powersetCard.mp hXE
    exact mem_powersetCard.mpr ⟨hxe.trans (hsub E hE), he⟩
  have hle := card_le_card hu
  rw [card_biUnion hdis, card_powersetCard] at hle
  convert hle using 1
  suffices (∑ E ∈ C, (powersetCard a E).card) = ∑ _E ∈ C, (a + 1) by
    rw [this, sum_const, nsmul_eq_mul, Nat.cast_id]
  exact sum_congr rfl fun E hE => by rw [card_powersetCard, hsize E hE, Nat.choose_succ_self_right]

/-- In the degree-48 model any two distinct points determine a unique
line. With no four on one line this applies to the collinear triples. -/
theorem trisecant_support (C : Finset (Finset ι)) (S : Finset ι)
    (hcount : C.card = Nat.choose 45 3 - Nat.choose 45 2)
    (hsize : ∀ E ∈ C, E.card = 3)
    (hsub : ∀ E ∈ C, E ⊆ S)
    (hunique : ∀ E ∈ C, ∀ F ∈ C, E ≠ F → (E ∩ F).card < 2) :
    282 ≤ S.card ∧ 165 - 2 * 40 < S.card := by
  have h := count_faces C S 2 hsize hsub hunique
  have hn : Nat.choose 45 3 - Nat.choose 45 2 = 13200 := by
    simp only [Nat.choose_eq_descFactorial_div_factorial]
    decide +kernel
  rw [hcount, hn] at h
  have hb : 282 ≤ S.card := by
    by_contra! ht
    have he : Nat.choose 281 2 = 39340 := by
      simp only [Nat.choose_eq_descFactorial_div_factorial]
      decide +kernel
    have hu := Nat.choose_le_choose 2 (show S.card ≤ 281 by omega)
    omega
  omega

end SecantCompletions
