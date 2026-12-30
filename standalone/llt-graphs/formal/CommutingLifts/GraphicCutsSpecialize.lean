module
public import CommutingLifts.GraphicCutsTranslate
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-!
# Dividing out a vertex coordinate before restricting to the smaller graph
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace GraphicCuts

open Finset
open scoped Classical

namespace Shift
open Polynomial

variable {I K : Type*} [CommRing K]

def back (v : I → K) : Option I → K
  | none => 0
  | some i => v i

def vertex (K I : Type*) [CommRing K] : Option I → K
  | none => 1
  | some _ => 0

def restrict (K I : Type*) [CommRing K] : Forms (Option I) K →+* Forms I K :=
  MvPolynomial.eval₂Hom MvPolynomial.C (fun i => i.elim 0 MvPolynomial.X)

theorem restrict_move (u : I → K) (f : Forms (Option I) K) :
    move u (restrict K I f) = (move (back u) f).map (restrict K I) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [restrict]
  | add f g hf hg => simp only [_root_.map_add, Polynomial.map_add, hf, hg]
  | mul_X f i hf =>
    rw [_root_.map_mul, _root_.map_mul (move u), hf, _root_.map_mul (move (back u)),
        Polynomial.map_mul]
    cases i <;> simp [restrict, back]

theorem eval_move (u : I → K) (f : Forms I K) :
    (move u f).eval 0 = f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add f g hf hg => simp [hf, hg]
  | mul_X f i hf => simp [hf]

theorem move_ne (u : I → K) {f : Forms I K} (h : f ≠ 0) : move u f ≠ 0 := by
  intro e
  have := eval_move u f
  rw [e, eval_zero] at this
  exact h this.symm

variable [IsDomain K]

theorem deg_mul (v : I → K) {f g : Forms I K} (h : f ≠ 0) (h' : g ≠ 0) :
    deg v (f*g) = deg v f + deg v g := by
  unfold deg
  rw [_root_.map_mul, natDegree_mul (move_ne _ h) (move_ne _ h')]

theorem deg_coordinate (v : I → K) (i : I) (hv : v i ≠ 0) :
    deg v (MvPolynomial.X i) = 1 := by
  unfold deg
  rw [move_X, natDegree_add_eq_right_of_natDegree_lt]
  · rw [natDegree_mul, natDegree_C, natDegree_X]
    · simp [hv]
    · exact X_ne_zero
  · rw [natDegree_C, natDegree_mul, natDegree_C, natDegree_X]
    · exact Nat.zero_lt_one
    · simp [hv]
    · exact X_ne_zero

theorem divide (v : I → K) {i : I} {g : Forms I K} (h : g ≠ 0) (hv : v i ≠ 0) (k : ℕ) :
    deg v (MvPolynomial.X i ^ k * g) = k + deg v g := by
  rw [deg_mul _ (pow_ne_zero _ (MvPolynomial.X_ne_zero _)) h]
  have hp := deg_coordinate v i hv
  unfold deg at hp ⊢
  rw [_root_.map_pow, natDegree_pow, hp, mul_one]

omit [IsDomain K] in
theorem after_zero (u v : I → K) (g : Forms (Option I) K) :
    deg (u - v) (restrict K I g) ≤ deg (back u - back v) g := by
  have e : back (u - v) = back u - back v := by
    funext i
    cases i <;> simp [back]
  unfold deg
  rw [restrict_move, e]
  exact natDegree_map_le

variable {V : Type*}

def edges (L : Square V) (y : V → I → K) (f : Forms I K) : Prop :=
  ∀ i j, deg (y i - y j) f ≤ L i j

def extend (y : V → I → K) : Option V → Option I → K
  | none => vertex K I
  | some i => back (y i)

/-- The new capacity is a bound for the first nonzero coefficient,
computed inside the formal polynomial ring over any integral domain. -/
theorem shortcut {L : Square (Option V)} {y : V → I → K} {g : Forms (Option I) K}
    {k : ℕ} (hs : Sym L) (hg : g ≠ 0)
    (h : edges L (extend y) (MvPolynomial.X none ^ k * g)) :
    legal L k ∧ edges (project L k) y (restrict K I g) := by
  have up (i : V) :
      k + deg (vertex K I - back (y i)) g ≤ L none (some i) := by
    rw [← divide _ hg (show (vertex K I - back (y i)) none ≠ 0 by simp [back, vertex])]
    exact h none (some i)
  have down (i : V) :
      k + deg (back (y i) - vertex K I) g ≤ L none (some i) := by
    rw [hs, ← divide _ hg (show (back (y i) - vertex K I) none ≠ 0 by simp [back, vertex])]
    exact h (some i) none
  refine ⟨fun i => (Nat.le_add_right _ _).trans (up i), ?_⟩
  intro i j
  apply le_trans (after_zero (y i) (y j) g)
  apply le_min
  · have e := h (some i) (some j)
    rw [deg_mul _ (pow_ne_zero _ (MvPolynomial.X_ne_zero _)) hg] at e
    exact le_trans (Nat.le_add_left _ _) e
  · have a := up j
    have b := down i
    have e := deg_add (back (y i) - vertex K I) (vertex K I - back (y j)) g
    rw [sub_add_sub_cancel] at e
    omega

end Shift

end GraphicCuts

end
end CommutingLifts
