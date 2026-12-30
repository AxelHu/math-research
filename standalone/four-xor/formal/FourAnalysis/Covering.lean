module

public import FourAnalysis.Energy

@[expose] public section

/-!
# External additive-combinatorial inputs

These are the polynomial Balog--Szemerédi--Gowers and Marton covering
statements for ordinary finite subsets. We normalize the small parameter
to be at most 1/2 so fixed multiplicative constants fit into the exponents.
No phase or Fourier hypothesis occurs in either input.
-/

namespace FourAnalysis.Inversion

noncomputable section
open Finset
open scoped BigOperators ComplexConjugate

open scoped Classical Pointwise

def BSG (Y : Type*) [AddCommGroup Y] [Fintype Y] (b : ℕ) : Prop :=
  ∀ (A : Finset Y) (ε : ℝ), A.Nonempty → 0 < ε → ε ≤ 1/2 →
    ε * (A.card : ℝ) ^ 3 ≤ energy A →
    ∃ B : Finset Y, B ⊆ A ∧ B.Nonempty ∧ ε ^ b * A.card ≤ B.card ∧
      ε ^ b * (B+B).card ≤ B.card

def Marton (Y : Type*) [AddCommGroup Y] (c : ℕ) : Prop :=
  ∀ (B : Finset Y) (ε : ℝ), B.Nonempty → 0 < ε → ε ≤ 1/2 →
    ε * (B+B).card ≤ B.card →
    ∃ (H : AddSubgroup Y) (U : Finset Y), Nat.card H ≤ B.card ∧
      ε ^ c * U.card ≤ 1 ∧ ∀ y ∈ B, ∃ u ∈ U, y-u ∈ H

variable {Y : Type*} [AddCommGroup Y] {b c : ℕ} {ε : ℝ}

/-- A coset carrying a polynomial fraction of the input. -/
def slice (B : Finset Y) (H : AddSubgroup Y) (u : Y) : Finset Y :=
  B.filter (fun y => y-u ∈ H)

lemma Marton.coset (hm : Marton Y c) (B : Finset Y) (hn : B.Nonempty)
    (he : 0 < ε) (he' : ε ≤ 1/2) (hd : ε * (B+B).card ≤ B.card) :
    ∃ (H : AddSubgroup Y) (u : Y), Nat.card H ≤ B.card ∧
      ε ^ c * B.card ≤ (slice B H u).card := by
  obtain ⟨H, U, hH, hU, hc⟩ := hm B ε hn he he' hd
  obtain ⟨x, hx⟩ := hn
  obtain ⟨v, hv, -⟩ := hc x hx
  obtain ⟨u, -, hu⟩ := exists_max_image U (fun w => (slice B H w).card) ⟨v, hv⟩
  refine ⟨H, u, hH, ?_⟩
  have hcov : B ⊆ U.biUnion (slice B H) := by
    intro y hy
    obtain ⟨w, hw, hm'⟩ := hc y hy
    exact mem_biUnion.mpr ⟨w, hw, mem_filter.mpr ⟨hy, hm'⟩⟩
  have hb : B.card ≤ U.card * (slice B H u).card := by
    refine (card_le_card hcov).trans (card_biUnion_le.trans ?_)
    simpa only [smul_eq_mul] using sum_le_card_nsmul U _ _ hu
  calc
    _ ≤ ε ^ c * ((U.card : ℝ) * (slice B H u).card) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hb) (by positivity)
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_of_le_one_left (Nat.cast_nonneg _) hU

variable [Fintype Y]

lemma pow_half_le {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/2) {n : ℕ} (hn : 0 < n) :
    t ^ n ≤ 1/2 :=
  (pow_le_of_le_one ht.le (by linarith) hn.ne').trans ht'

def cosetCost (b c : ℕ) : ℕ := 4 * (b + b * c) + 1

theorem energy_coset (hb : BSG Y b) (hm : Marton Y c) (hb' : 0 < b)
    (A : Finset Y) (N : ℕ) (hN : 0 < N) (he : 0 < ε) (he' : ε ≤ 1/2)
    (hl : ε * N ≤ A.card) (hu : A.card ≤ N)
    (henergy : ε ^ 4 * (N : ℝ) ^ 3 ≤ energy A) :
    ∃ (H : AddSubgroup Y) (u : Y), Fintype.card H ≤ N ∧
      ε ^ cosetCost b c * N ≤ (slice A H u).card := by
  have hA : A.Nonempty := card_pos.mp (by
    have hpos : (0 : ℝ) < A.card := lt_of_lt_of_le (by positivity) hl
    exact_mod_cast hpos)
  have hε := pow_half_le he he' (show 0 < 4 by decide)
  obtain ⟨B, hBA, hB, hlB, hdB⟩ := hb A (ε ^ 4) hA (by positivity) hε
    ((mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hu) 3)
      (by positivity : 0 ≤ ε ^ 4)).trans henergy)
  obtain ⟨H, u, hH, hU⟩ := hm.coset B hB (by positivity)
    (pow_half_le (by positivity) hε hb') hdB
  rw [Nat.card_eq_fintype_card] at hH
  refine ⟨H, u, hH.trans ((card_le_card hBA).trans hu), ?_⟩
  have hs : slice B H u ⊆ slice A H u := filter_subset_filter _ hBA
  calc
    _ = ((ε ^ 4) ^ b) ^ c * ((ε ^ 4) ^ b * (ε * N)) := by
      rw [cosetCost, pow_add, pow_one, pow_mul, pow_add, pow_mul]
      ring
    _ ≤ ((ε ^ 4) ^ b) ^ c * B.card :=
      mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hl (by positivity)).trans hlB)
        (by positivity)
    _ ≤ _ := hU.trans (Nat.cast_le.mpr (card_le_card hs))

end
end FourAnalysis.Inversion
