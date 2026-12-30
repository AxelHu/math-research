module
public import PriceSplit.Three

/-!
# Prescribed row sets and invertible completion
-/

@[expose] public section

namespace PhasePrices.Split

open Finset

variable {K α ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]

/-- For a chosen independent row family, the size bound is tested using
minors with the original row and column indices. -/
theorem two_bases_on (A : Matrix α ι K) (J : Finset α)
    (ha : LinearIndependent K (onRows A J).row) (r : ℕ)
    (bound : ∀ R ⊆ J, ∀ I I', Double A R I I' → #R ≤ r) :
    ∃ (f : J ↪ ι) (c : J → K), (∀ j, c j ≠ 0) ∧
      (onRows A J - monomial f c).rank ≤ 3 * r := by
  classical
  apply two_bases _ ha
  intro R I I' h
  have hs : R.image Subtype.val ⊆ J := image_subset_iff.mpr fun j _ => j.property
  have he := bound _ hs I I' h.ambient
  rwa [card_image_of_injective _ Subtype.val_injective] at he

/-- The same bound 3r applies to the entire change, including
restoration of invertibility outside the prescribed row set. -/
theorem two_bases_gl (A : Matrix ι ι K) (ha : IsUnit A) (J : Finset ι)
    (r : ℕ) (bound : ∀ R ⊆ J, ∀ I I', Double A R I I' → #R ≤ r) :
    ∃ (C : Matrix ι ι K) (f : J ↪ ι) (c : J → K), IsUnit C ∧
      (∀ j, c j ≠ 0) ∧ onRows C J = monomial f c ∧
      (A - C).rank ≤ 3 * r := by
  obtain ⟨f, c, hc, hd⟩ := two_bases_on A J
    (onRows_independent (Matrix.linearIndependent_rows_of_isUnit ha) J) r bound
  obtain ⟨C, hu, he, hr⟩ := complete_rows A ha J _ (monomial_independent f c hc)
  exact ⟨C, f, c, hu, hc, he, hr.trans hd⟩

/-- A single statement producing a largest pair of disjoint column
bases and the resulting invertible replacement. -/
theorem two_bases_max_gl (A : Matrix ι ι K) (ha : IsUnit A) (J : Finset ι) :
    ∃ R ⊆ J, ∃ I I', Double A R I I' ∧
      (∀ R' ⊆ J, ∀ S S', Double A R' S S' → #R' ≤ #R) ∧
      ∃ (C : Matrix ι ι K) (f : J ↪ ι) (c : J → K), IsUnit C ∧
        (∀ j, c j ≠ 0) ∧ onRows C J = monomial f c ∧
        (A - C).rank ≤ 3 * #R := by
  obtain ⟨R, hsub, I, I', hd, hmax⟩ := exists_max_double_on A J
  exact ⟨R, hsub, I, I', hd, hmax, two_bases_gl A ha J _ hmax⟩

end PhasePrices.Split
