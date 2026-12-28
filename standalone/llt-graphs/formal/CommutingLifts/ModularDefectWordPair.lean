module
public import CommutingLifts.ModularDefectComparison

/-!
# Exact polynomial factorization on pairs of words, including repeated letters
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace ModularDefect

open Finset Module
open scoped Classical

open Cumulants Equiv

namespace Board

variable {n m : ℕ} {W : Board (Fin n)} {a b j : Fin n} {U : Finset (Fin n)}
    {L : Type*} [LinearOrder L]


open Polynomial

def numerator (W : Board (Fin n)) (a b j : Fin n) (w : Fin n → L) : ℤ[X] :=
  (1+X)*X^(W.middle b j).inversions w - X*X^W.inversions w -
    X^(W.endBoard a b j).inversions w

def squareWeight (W : Board (Fin n)) (a b j : Fin n) (U : Finset (Fin n))
    (w : Fin n → L) : ℤ[X] :=
  if w a ≤ w j ∧ w j < w b then
    X^W.inversions (w ∘ swap a b) * bracket (between U w (w a) (w b)) else 0

theorem word_cases (h : W.Triangle a b j) (w : Fin n → L) :
    W.numerator a b j w =
      (if w a ≤ w j ∧ w j < w b then (X-1) * X^(W.inversions w+1) else 0) -
      (if w b ≤ w j ∧ w j < w a then (X-1) * X^(W.inversions w) else 0) := by
  have he : W.middle b j a j = 0 := by simp [middle,addEdge,h.left.ne,h.last]
  rw [numerator,endBoard,inc (lt_trans h.left h.right) he,middle,inc h.right h.first]
  by_cases u : w j < w b <;> by_cases v : w j < w a
  all_goals
    simp [← not_lt,u,v,pow_succ]
    ring

theorem positive_pair (h : Twins W a b j U) (w : Fin n → L)
    (e : w a ≤ w j ∧ w j < w b) :
    W.numerator a b j w + W.numerator a b j (w ∘ swap a b) =
      (X-1)^2 * (W.squareWeight a b j U w + W.squareWeight a b j U (w ∘ swap a b)) := by
  have ne : ¬(w b ≤ w j ∧ w j < w a) := fun g => e.2.not_ge g.1
  have hj := h.right.ne'
  have hk := (lt_trans h.left h.right).ne'
  simp only [word_cases h.toTriangle, squareWeight, Function.comp_apply,
    swap_apply_left,swap_apply_right,swap_apply_of_ne_of_ne hk hj, e,ne,true_and,ite_true,ite_false]
  rw [lower_upper h w (lt_of_le_of_lt e.1 e.2),pow_add]
  linear_combination -(X-1) * X^W.inversions (w ∘ swap a b) *
    bracket_mul (between U w (w a) (w b))

theorem word_pair (h : Twins W a b j U) (w : Fin n → L) :
    W.numerator a b j w + W.numerator a b j (w ∘ swap a b) =
      (X-1)^2 * (W.squareWeight a b j U w + W.squareWeight a b j U (w ∘ swap a b)) := by
  by_cases e : w a ≤ w j ∧ w j < w b
  · exact positive_pair h w e
  have hj := h.right.ne'
  have hk := (lt_trans h.left h.right).ne'
  by_cases g : w b ≤ w j ∧ w j < w a
  · have r := positive_pair h (w ∘ swap a b) (by
      simpa only [Function.comp_apply,swap_apply_left,swap_apply_right,
        swap_apply_of_ne_of_ne hk hj] using g)
    have hh : (w ∘ swap a b) ∘ swap a b = w :=
      funext fun x => congrArg w (swap_apply_self a b x)
    rwa [hh,add_comm,add_comm (W.squareWeight a b j U _)] at r
  simp only [word_cases h.toTriangle,squareWeight,Function.comp_apply,swap_apply_left,
    swap_apply_right,swap_apply_of_ne_of_ne hk hj,e,g,ite_false,sub_zero,add_zero,mul_zero]

end Board

end ModularDefect

end
end CommutingLifts
