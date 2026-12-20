import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two horizontal levels in a planar conformal system

All formulas are total functions. The geometric estimates are made on
the closed square and on the closed disk of radius eight. A letter with
first coordinate true denotes the positive level. Only (false, 0) has
a nonzero Möbius coefficient.
-/

namespace TwoLines

noncomputable section

abbrev Letter (N : ℕ) := Bool × Fin N

def plus (N : ℕ) [NeZero N] : Letter N := (true, 0)

def minus (N : ℕ) [NeZero N] : Letter N := (false, 0)

def box := {z : ℂ | |z.re| ≤ 1 ∧ |z.im| ≤ 1}

def U := {z : ℂ | |z.re| < 1 ∧ |z.im| < 1}

def eps (N : ℕ) : ℝ := 1 / (1000 * (N:ℝ))

def H (z : ℂ) := -Complex.I * Complex.exp (2*z)

variable {N : ℕ}

def sign (i : Letter N) : ℝ := if i.1 then 1 else -1

def height (i : Letter N) : ℝ := sign i * Real.pi / 4

def p (i : Letter N) : ℝ := sign i * (1 + (i.2.val:ℝ) / (10 * N))

def coeff (i : Letter N) : ℝ := if i.1 = false ∧ i.2.val = 0 then 1/16 else 0

def denom (i : Letter N) (w : ℂ) : ℂ := 1 - (coeff i : ℂ) * w

def T (i : Letter N) (w : ℂ) : ℂ := (p i : ℂ) + eps N * w / denom i w

def dT (i : Letter N) (w : ℂ) : ℂ := (eps N : ℂ) / denom i w ^ 2

def value (i : Letter N) (z : ℂ) : ℂ := (sign i : ℂ) * T i (H z)

def f (i : Letter N) (z : ℂ) : ℂ := (height i : ℂ) * Complex.I + Complex.log (value i z) / 2

def df (i : Letter N) (z : ℂ) : ℂ := H z * dT i (H z) / T i (H z)

def invEq (N : ℕ) (K : Set ℂ) := K = ⋃ i : Letter N, f i '' K

end
end TwoLines
