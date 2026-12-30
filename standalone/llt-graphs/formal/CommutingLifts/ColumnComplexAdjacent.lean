module
public import CommutingLifts.ColumnComplexCorners
public import Mathlib.Tactic.Ring

/-!
# Commutation of an adjacent interchange with the weighted growth step
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace ColumnComplex

open Finset
open scoped Classical

namespace Walk

variable {K : Type*} [CommRing K] (q : K)

abbrev Cost (K : Type*) := ℕ → ℕ → K

/-- Pair the image of the input basis vector with f. -/
def interchange (f : Cost K) (a b : ℕ) : K :=
  if a < b then f b a
  else if a = b then f a b
  else (1-q) * f a b + q * f b a

/-- The prefactor accounts for earlier slots at the given height. -/
def grow (u : ℕ → K) (f : Cost K) (a b : ℕ) : K :=
  u a * f (a+1) b + u b * (if a = b then q else 1) * f a (b+1)

theorem commutes (u : ℕ → K) (f : Cost K) (a b : ℕ) :
    interchange q (grow q u f) a b = grow q u (interchange q f) a b := by
  rcases lt_trichotomy a b with h|h|h
  · rcases Nat.eq_or_lt_of_le h with g|g
    · subst b
      simp [interchange, grow]
      split_ifs <;> first | omega | ring
    · have h' : a < b+1 := by omega
      simp [interchange, grow, h, ne_of_lt h, ne_of_gt h, g, h']
      ring
  · subst b
    simp [interchange, grow]
    ring
  · rcases Nat.eq_or_lt_of_le h with g|g
    · subst a
      simp [interchange, grow]
      split_ifs <;> first | omega | ring
    · have a₁ : ¬a < b+1 := by omega
      have a₂ : ¬a+1 < b := by omega
      have a₃ : a ≠ b+1 := by omega
      have a₄ : a+1 ≠ b := by omega
      simp [interchange, grow, h.not_gt, h.ne, h.ne', a₁, a₂, a₃, a₄]
      ring

/-- On endpoint coefficients one uses the transposed action. -/
def onEndpoints (f : Cost K) (a b : ℕ) : K :=
  if a < b then q * f b a
  else if a = b then f a b else (1-q) * f a b + f b a

theorem rise (f : Cost K) (fixed : ∀ a b, onEndpoints q f a b = f a b) {a b : ℕ}
    (hlt : a < b) : f a b = q * f b a := by
  simpa only [onEndpoints, ite_eq_left hlt] using (fixed a b).symm

end Walk

end ColumnComplex

end
end CommutingLifts
