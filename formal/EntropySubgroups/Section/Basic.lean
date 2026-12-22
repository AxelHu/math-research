import EntropySubgroups.Defs

/-!
# Finite laws, including atoms of mass zero

The convolution is the law of a sum with independent inputs.
The logarithm is natural and the zero-mass term vanishes.
-/

noncomputable section

open Finset Real

namespace EntropySubgroups.Section

variable {α : Type*} [Fintype α]

/-- A probability mass function on a finite alphabet. -/
def IsLaw (w : α → ℝ) : Prop :=
  (∀ x, 0 ≤ w x) ∧ ∑ x, w x = 1

/-- Shannon entropy in nats. -/
def H (w : α → ℝ) : ℝ :=
  ∑ x, w x * (-log (w x))

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Discrete convolution on the group. -/
def conv (w v : G → ℝ) (z : G) : ℝ :=
  ∑ x, w x * v (z - x)

/-- Entropy of the sum of two independent group-valued variables. -/
def Hsum (w v : G → ℝ) : ℝ :=
  H (conv w v)

end EntropySubgroups.Section
