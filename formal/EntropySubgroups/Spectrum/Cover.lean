import Mathlib.Combinatorics.Additive.PluenneckeRuzsa
import Mathlib.Combinatorics.Additive.RuzsaCovering
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A small covering and polynomially growing boxes

For each possible carry in a cover of D+D by translates of D, the box
has one integer coefficient. Adding any element of D increases the bound
on one coefficient by one. No independence of the carries is required.
-/

noncomputable section

open Finset
open scoped Pointwise

namespace EntropySubgroups.Spectrum

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {R : ℝ}

theorem one_le_doubling {A : Finset G} (hA : A.Nonempty)
    (hR : ((A - A).card : ℝ) ≤ R * A.card) : 1 ≤ R := by
  have hpos : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  apply le_of_mul_le_mul_right _ hpos
  rw [one_mul]
  exact le_trans (by exact_mod_cast card_le_card_sub_right hA) hR

/-- The Plünnecke--Ruzsa inequality and a single application of covering. -/
theorem exists_carries (A : Finset G) (hA : A.Nonempty)
    (hR : ((A - A).card : ℝ) ≤ R * A.card) :
    ∃ X ⊆ A - A + (A - A), (X.card : ℝ) ≤ R ^ 5 ∧
      A - A + (A - A) ⊆ X + (A - A) := by
  apply ruzsa_covering_add hA
  have hthree : A - A + (A - A) + A = (3 : ℕ) • A - (2 : ℕ) • A := by
    rw [show (3 : ℕ) • A = (2 : ℕ) • A + A from succ_nsmul A 2, two_nsmul]
    simp only [sub_eq_add_neg, neg_add]
    ac_rfl
  rw [hthree]
  have hp := (NNRat.cast_le (K := ℝ)).mpr
    (pluennecke_ruzsa_inequality_nsmul_sub_nsmul_sub hA A 3 2)
  simp only [NNRat.cast_mul, NNRat.cast_pow, NNRat.cast_div, NNRat.cast_natCast] at hp
  have ha : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  exact le_trans hp (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) ((div_le_iff₀ ha).mpr hR) 5) ha.le)

private def grid (X : Finset G) (k : ℕ) : Finset G :=
  univ.image (fun f : ↥X → Fin (k+1) => ∑ i, (f i).val • i.val)

private theorem grid_card (X : Finset G) (k : ℕ) :
    (grid X k).card ≤ (k+1)^X.card := by
  unfold grid
  apply card_image_le.trans
  simp only [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
  exact le_rfl

private theorem zero_mem_grid (X : Finset G) (k : ℕ) : (0 : G) ∈ grid X k := by
  refine mem_image.mpr ⟨fun _ => 0, mem_univ _, ?_⟩
  simp

private theorem grid_add (X : Finset G) (k : ℕ) : grid X k + X ⊆ grid X (k+1) := by
  intro y hy
  obtain ⟨a, ha, x, hx, rfl⟩ := mem_add.mp hy
  obtain ⟨f, _, rfl⟩ := mem_image.mp ha
  let j : ↥X := ⟨x, hx⟩
  let g (i : ↥X) : Fin (k+1+1) := if i = j then (f i).succ else (f i).castSucc
  have h (i : ↥X) :
      (g i).val • i.val = (f i).val • i.val + if i = j then i.val else 0 := by
    by_cases hi : i = j
    · simp only [g, if_pos hi, Fin.val_succ, succ_nsmul]
    · simp only [g, if_neg hi, Fin.val_castSucc, add_zero]
  refine mem_image.mpr ⟨g, mem_univ _, ?_⟩
  simp only [h, sum_add_distrib, Fintype.sum_ite_eq']
  rfl

/-- A family of sets containing D with a uniform upper bound and one-step
growth containing all translations of the preceding set by D. -/
theorem exists_boxes {D X : Finset G} (hcover : D + D ⊆ X + D) :
    ∃ B : ℕ → Finset G, ∀ k, D ⊆ B k ∧ B k + D ⊆ B (k+1) ∧
      (B k).card ≤ (k+1)^X.card * D.card := by
  refine ⟨fun k => grid X k + D, fun k => ⟨?_, ?_, ?_⟩⟩
  · intro d hd
    exact mem_add.mpr ⟨0, zero_mem_grid X k, d, hd, zero_add d⟩
  · change grid X k + D + D ⊆ grid X (k+1) + D
    rw [add_assoc]
    calc
      _ ⊆ grid X k + (X + D) := add_subset_add (Subset.refl _) hcover
      _ = grid X k + X + D := (add_assoc _ _ _).symm
      _ ⊆ _ := add_subset_add (grid_add X k) (Subset.refl _)
  · exact card_add_le.trans (Nat.mul_le_mul_right _ (grid_card X k))

end EntropySubgroups.Spectrum
