module
public import CommutingLifts.GraphicCutsPaths
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.Polynomial.Div

/-!
# Cut linear forms and translation along the edge directions
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace GraphicCuts

open Finset
open scoped Classical

namespace Shift

open MvPolynomial

variable {K I : Type*} [CommRing K]

def includeOld : Forms I K →+* Forms (Option I) K := (rename some).toRingHom

@[simp] theorem include_C (r : K) :
    includeOld (I := I) (C r) = C r := by simp [includeOld]

@[simp] theorem include_X (i : I) :
    includeOld (K := K) (X i) = X (some i) := by simp [includeOld]

theorem restrict_old (f : Forms I K) :
    restrict K I (includeOld f) = f := by
  induction f using MvPolynomial.induction_on with
  | C r => simp [restrict]
  | add f g hf hg => simp [hf,hg]
  | mul_X f i hf => rw [map_mul, map_mul, hf, include_X]; simp [restrict]

theorem include_move (f : Forms I K) (v : Option I → K) :
    move v (includeOld f) = Polynomial.map includeOld (move (fun i => v (some i)) f) := by
  induction f using MvPolynomial.induction_on with
  | C r => simp
  | add f g hf hg => simp only [_root_.map_add, Polynomial.map_add, hf, hg]
  | mul_X f i hf =>
    rw [map_mul, map_mul, hf, include_X, map_mul, Polynomial.map_mul]
    simp

abbrev Coordinates : ℕ → Type
  | 0 => Empty
  | n+1 => Option (Coordinates n)

abbrev Form (n : ℕ) (K : Type*) [CommRing K] := Forms (Coordinates n) K

def directions (K : Type*) [CommRing K] :
    (n : ℕ) → Labels n → Coordinates n → K
  | 0 => fun _ i => i.elim
  | n+1 => extend (directions K n)

def linear : (n : ℕ) → (Labels n → K) → Form n K
  | 0, _ => 0
  | n+1, c => C (c none - c (base (n+1))) * X none +
      includeOld (linear n (fun i => c (some i)))

theorem linear_zero (n : ℕ) : linear n (fun _ => (0 : K)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [linear, ih]

theorem linear_rest (n : ℕ) (c : Labels (n+1) → K) :
    restrict K (Coordinates n) (linear (n+1) c) = linear n (fun i => c (some i)) := by
  rw [linear, map_add, map_mul, restrict_old]
  simp [restrict]

theorem linear_vertex (n : ℕ) (c : Labels (n+1) → K) (hc : c none = 1)
    (h : ∀ i, c (some i) = 0) : linear (n+1) c = X none := by
  rw [linear, hc, base, h, funext h, linear_zero]
  simp

theorem root_zero (K : Type*) [CommRing K] (n : ℕ) (i : Coordinates n) :
    directions K n (base n) i = 0 := by
  induction n with
  | zero => cases i
  | succ n ih =>
    cases i
    · rfl
    · exact ih _

theorem along (n : ℕ) (c : Labels n → K) (i j : Labels n) :
    move (directions K n i - directions K n j) (linear n c) =
      Polynomial.C (linear n c) + Polynomial.C (C (c i - c j)) * Polynomial.X := by
  induction n with
  | zero =>
    cases i
    cases j
    simp [linear]
  | succ n ih =>
    have ht (p : Labels (n+1)) :
        (fun a => directions K (n+1) p (some a)) = directions K n (p.getD (base n)) := by
      cases p
      · funext a
        exact (root_zero K n a).symm
      · rfl
    rw [linear, map_add, map_mul, move_C, move_X, include_move,
      show (fun a => (directions K (n+1) i - directions K (n+1) j) (some a)) =
        directions K n (i.getD (base n)) - directions K n (j.getD (base n)) by
          rw [← ht, ← ht]; rfl, ih]
    cases i <;> cases j <;>
      simp [directions, extend, vertex, back, base] <;> ring

end Shift

end GraphicCuts

end
end CommutingLifts
