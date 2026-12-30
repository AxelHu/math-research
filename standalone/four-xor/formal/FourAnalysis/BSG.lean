module

public import FourAnalysis.Neighbourhood
public import Mathlib.Combinatorics.Additive.PluenneckeRuzsa

@[expose] public section

/-!
# A polynomial Balog--Szemerédi--Gowers bound for ordinary subsets

The power 72 is a convenient uniform value. Optimal exponents are
irrelevant for the inverse implication.
-/

namespace FourAnalysis.Inversion

noncomputable section
open Finset
open scoped BigOperators ComplexConjugate

open scoped Classical Pointwise
open Popular
variable {Y : Type*} [AddCommGroup Y] [Fintype Y] {ε n : ℝ}

/-- Each round of taking popular differences has a polynomial cost. -/
private lemma pop_round (A : Finset Y) (hn : 0 < n)
    (he : 0 < ε) {i : ℕ} (ha : ε ^ i * A.card ≤ n) (j : ℕ) :
    ε ^ (2 * i + j) * (pop A (ε ^ j * n)).card ≤ n := by
  apply le_of_mul_le_mul_left _ hn
  calc
    _ = (ε ^ i) ^ 2 * ((ε ^ j * n) * (pop A (ε ^ j * n)).card) := by
      rw [pow_add, mul_comm 2 i, pow_mul]
      ring
    _ ≤ (ε ^ i) ^ 2 * (A.card : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_left (pop_size A _) (sq_nonneg _)
    _ ≤ _ := by
      rw [← mul_pow, ← sq]
      exact pow_le_pow_left₀ (by positivity) ha 2

omit [Fintype Y] in
private lemma sumset_step (B : Finset Y) (hB : 0 < (B.card : ℝ)) (he : 0 < ε)
    (hd : ε ^ 36 * (B-B).card ≤ B.card) : ε ^ 72 * (B+B).card ≤ (B.card : ℝ) := by
  have ht : ((B+B).card : ℝ) * B.card ≤ ((B-B).card : ℝ) * (B-B).card := by
    exact_mod_cast ruzsa_triangle_inequality_add_sub_sub B B B
  apply le_of_mul_le_mul_right _ hB
  calc
    _ = ε ^ 72 * ((B+B).card * (B.card : ℝ)) := by ring
    _ ≤ ε ^ 72 * ((B-B).card * ((B-B).card : ℝ)) :=
      mul_le_mul_of_nonneg_left ht (by positivity)
    _ = (ε ^ 36 * (B-B).card) ^ 2 := by ring
    _ ≤ _ := by rw [← sq]; exact pow_le_pow_left₀ (by positivity) hd 2

/-- A formal proof of the general additive energy input. -/
theorem polynomial_bsg (Y : Type*) [AddCommGroup Y] [Fintype Y] : BSG Y 72 := by
  intro A ε hA he he' ha
  let n : ℝ := A.card
  have hn : 0 < n := Nat.cast_pos.mpr hA.card_pos
  let D := pop A (ε ^ 2 * n)
  let E := pop D (ε ^ 10 * n)
  let U := pop E (ε ^ 4 * n)
  have hD : ε ^ 2 * D.card ≤ n :=
    pop_round A hn he (i := 0) (by simp [n]) 2
  have hE : ε ^ 14 * E.card ≤ n := pop_round D hn he hD 10
  have hU : ε ^ 32 * U.card ≤ n := pop_round E hn he hE 4
  obtain ⟨S, hSA, hs, hh⟩ := select_nbr A D hA he he' (many_edges A hA he he' ha)
  have hs' : 0 < (S.card : ℝ) := lt_of_lt_of_le (by positivity : 0 < ε ^ 3 * n) hs
  obtain ⟨B, hBS, hB, hb⟩ := select_vertices S E hs' hh
  have hnext : ε ^ 4 * n ≤ (S.card : ℝ) / 2 := by
    have hp : ε * (ε ^ 3 * n) ≤ (1/2) * (S.card : ℝ) :=
      mul_le_mul_of_nonneg he' hs he.le (Nat.cast_nonneg _)
    linarith
  have hlow : ε ^ 4 * n ≤ (B.card : ℝ) := hnext.trans hB
  have hpos : 0 < (B.card : ℝ) := lt_of_lt_of_le (by positivity : 0 < ε ^ 4 * n) hlow
  have hdiff : B-B ⊆ U := by
    intro d hd
    obtain ⟨x, hx, z, hz, rfl⟩ := mem_sub.mp hd
    exact (mem_pop _ _ _).mpr (hnext.trans (common_good S E (hb x hx) (hb z hz)))
  refine ⟨B, hBS.trans hSA, card_pos.mp (Nat.cast_pos.mp hpos), ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one he.le (by linarith) (by decide : 4 ≤ 72)) hn.le).trans hlow
  · apply sumset_step B hpos he
    calc
      _ ≤ ε ^ 36 * U.card := mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (card_le_card hdiff)) (by positivity)
      _ = ε ^ 4 * (ε ^ 32 * U.card) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hU (by positivity : 0 ≤ ε ^ 4)).trans hlow

end
end FourAnalysis.Inversion
