import MovingExceptions.ThreeFactor

/-! A rotating direction beats all three output-quotient constructions
for triples of ordinary quadratics on a fixed product. -/
noncomputable section
namespace MovingExceptions.ThreeRows
open Module Set MeasureTheory MovingExceptions.Quadratics
open scoped ENNReal

open MovingExceptions.Fixed

def costUnits (j : ℕ) : ℕ := 6 * min j 8 + 20 * (j-8)
def polynomialLoss (j : ℕ) : ℕ := Nat.choose 12 2 - Nat.choose (j+2) 2
def formLoss (j : ℕ) : ℕ := Nat.choose 11 2 - Nat.choose (j+1) 2

theorem counts_table :
    3*25 < costUnits 10 ∧
    (∀ i : Fin 11, (costUnits i ≤ 25 ↔ i.val ≤ 4) ∧
      (costUnits i ≤ 50 ↔ i.val ≤ 8) ∧ (costUnits i ≤ 75 ↔ i.val ≤ 9)) ∧
    (polynomialLoss 4 - 2, 2*(polynomialLoss 8 - 1), 3*polynomialLoss 9,
      3*polynomialLoss (8+1) - (10-8-1)) = (49,40,33,32) ∧
    (formLoss 4 - 2, 2*(formLoss 8 - 1), 3*formLoss 9,
      3*formLoss (8+1) - (10-8-1)) = (43,36,30,29) := by
  decide +kernel

theorem contraction (m : ℕ) (hm : 1 < m) :
    ((m : ℝ)^(-(25:ℝ)/6))^6 = ((m : ℝ)^25)⁻¹ := by
  rw [← Real.rpow_natCast,← Real.rpow_mul (by positivity)]
  rw [show -(25:ℝ)/6 * ↑(6:ℕ) = -↑(25:ℕ) by norm_num]
  rw [Real.rpow_neg (by positivity),Real.rpow_natCast]

theorem thirty_two {m : Fin 8 → ℕ} (K : Fin 8 → Set ℝ)
    (hm : ∀ i, 1 < m i) (hk : ∀ i, K i ⊆ Set.Icc 0 1)
    (b s : ∀ i, Fin (m i) → ℝ)
    (hs : ∀ i j, |s i j| ≤ (m i : ℝ)^(-(25:ℝ)/6))
    (he : ∀ i, K i = ⋃ j, (fun x => b i j + s i j * x) '' K i)
    (S : Set X) (hS : ∀ x ∈ S, ∀ i, x (.inl i) ∈ K i) :
    LinearIndependent ℝ term ∧ Function.Surjective word ∧
    dimH (Set.univ : Set Rows) = 198 ∧
    ∃ R : Set Rows, dimH R = 166 ∧ ∀ a ∈ R, volume (observe a '' S) = 0 := by
  have hc (i : Fin 8) : LineCover (m i) 6 25 (K i) :=
    LineCover.of_affine (hm i) (hk i) (b i) (s i) _
      (by positivity) (contraction (m i) (hm i)).le (hs i) (he i)
  refine ⟨basis.1,basis.2,?_,encode '' good,chart_dimension,?_⟩
  · rw [Real.dimH_univ_eq_finrank,ambient]
    norm_num
  rintro _ ⟨p,_,rfl⟩
  exact family_null S hS (eight_free hc) p

end MovingExceptions.ThreeRows
