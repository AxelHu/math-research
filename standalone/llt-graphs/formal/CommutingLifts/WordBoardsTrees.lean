module
public import CommutingLifts.WordBoardsShortcut

/-!
# Rooted trees with the parent of each variable earlier in the order
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace WordBoards

open Finset
open scoped Classical

open Polynomial GraphicCuts GraphicCuts.Shift

/-- The first label to be eliminated is none, and t.1 is its parent.
The empty assignment still has one vertex, the root. -/
abbrev Parents : ℕ → Type
  | 0 => Unit
  | n+1 => Labels n × Parents n

def suffix {I S : Type*} (z : Option I → S) (i : I) : S := z (some i)

variable {R S : Type*} [CommRing R] [CommRing S]

def branch : (n : ℕ) → Parents n → (Coordinates n → S) → Labels n → S[X]
  | 0, _, _, _ => 1
  | n+1, t, z, none => branch n t.2 (suffix z) t.1 * (X - C (z none))
  | n+1, t, z, some i => branch n t.2 (suffix z) i

def term : (n : ℕ) → (Coordinates n → S) → Orders n → S
  | 0, _, _ => 1
  | n+1, z, u => term n (suffix z) u.2 * (z none)^u.1

theorem branch_monic (n : ℕ) (t : Parents n) (z : Coordinates n → S) (i : Labels n) :
    (branch n t z i).Monic := by
  induction n with
  | zero => exact monic_one
  | succ n ih =>
    cases i with
    | none => exact (ih _ _ _).mul (monic_X_sub_C _)
    | some i => exact ih _ _ _

theorem branch_map (n : ℕ) (g : R →+* S) (t : Parents n) (z : Coordinates n → R) (i : Labels n) :
    (branch n t z i).map g = branch n t (g ∘ z) i := by
  induction n with
  | zero => exact Polynomial.map_one _
  | succ n ih =>
    cases i with
    | none => rw [branch, branch, Polynomial.map_mul, ih]; simp; rfl
    | some i => exact ih _ _ _

theorem attach_eq (n : ℕ) (g : R →+* S) (t : Parents (n+1)) (z : Coordinates n → R)
    (y : Coordinates (n+1) → S) (hy : g ∘ z = suffix y) :
    attach g (y none) (branch n t.2 z) t.1 = branch (n+1) t y := by
  funext i
  cases i <;> simp only [attach, branch, branch_map, hy]

theorem term_map (n : ℕ) (g : R →+* S) (z : Coordinates n → R) (u : Orders n) :
    g (term n z u) = term n (g ∘ z) u := by
  induction n with
  | zero => exact map_one _
  | succ n ih =>
    rw [term, term, _root_.map_mul, ih, _root_.map_pow]
    rfl

theorem eval_term (n : ℕ) (g : R →+* S) (z : Coordinates n → S) (u : Orders n) :
    MvPolynomial.eval₂Hom g z (term n MvPolynomial.X u) = term n z u := by
  rw [term_map, show (MvPolynomial.eval₂Hom g z) ∘ MvPolynomial.X = z by ext; simp]

theorem eval_step {I : Type*} (g : R →+* S) (z : Option I → S)
    (f : MvPolynomial (Option I) R) :
    MvPolynomial.eval₂Hom g z f =
      eval₂ (MvPolynomial.eval₂Hom g (suffix z)) (z none)
        (MvPolynomial.optionEquivLeft R I f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f h hf hh => rw [map_add, hf, hh, map_add, eval₂_add]
  | mul_X f i hf =>
    rw [_root_.map_mul, hf, _root_.map_mul, eval₂_mul]
    cases i <;> simp [suffix]

theorem eval_all {I : Type*} (g : R →+* S) (z : Option I → S)
    (D : AddSubgroup S)
    (h : ∀ (k : ℕ) (a : MvPolynomial I R),
      MvPolynomial.eval₂Hom g (suffix z) a * z none ^ k ∈ D)
    (f : MvPolynomial (Option I) R) : MvPolynomial.eval₂Hom g z f ∈ D := by
  rw [eval_step]
  induction (MvPolynomial.optionEquivLeft R I f) using Polynomial.induction_on' with
  | add p q hp hq => rw [eval₂_add]; exact D.add_mem hp hq
  | monomial k a => rw [← C_mul_X_pow_eq_monomial, eval₂_mul, eval₂_C, eval₂_pow, eval₂_X]; exact h k a

end WordBoards

end
end CommutingLifts
