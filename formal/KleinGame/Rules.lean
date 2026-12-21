import KleinGame.Roots
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases

/-!
# Signed reflections on the computational basis

The phase index is taken modulo eight. The reflection of a basis
label uses addition and subtraction modulo four.
-/

namespace KleinGame

def shift (s : Q) : Q := if s = 1 then 1 else if s = 3 then 3 else 0

def move (s u : Q) := shift s - u

def exponent (a s u : Q) : Fin 8 :=
  if s = 2 then -(2 * Fin.ofNat 8 u.val)
  else if s = 3 then 1 + 2 * Fin.ofNat 8 u.val + if a = 3 then 4 else 0
  else 0

theorem twice : ∀ s u : Q, move s (move s u) = u := by decide

theorem oppose : ∀ a s u : Q, exponent a s u + exponent a s (move s u) = 0 := by
  decide

def turn (x : Row) (u : Basis) : Basis := fun a => move (ask x a) (u a)

theorem turn_twice (x : Row) (u : Basis) : turn x (turn x u) = u :=
  funext fun _ => twice _ _

def power (x : Row) (u : Basis) : Fin 8 :=
  ∑ a, exponent a (ask x a) (u a)

def marked (u : Basis) : Bool :=
  decide (u 0 + u 2 = u 1 + u 3 ∧ (u 0 + u 2 = 0 ∨ u 0 + u 2 = 2))

def square (u : Basis) : Fin 8 := (Fin.ofNat 8 (u 2 - u 3).val) ^ 2

theorem entries (u : Basis) : ![u 0, u 1, u 2, u 3] = u := by
  funext a
  fin_cases a <;> rfl

end KleinGame
