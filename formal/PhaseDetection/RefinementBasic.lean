import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators

/-!
# Paired readouts and phase defects

For each readout, the two local permutations act independently on the copy
index. The convention is that output row i reads input row π(i).
-/

namespace PhaseDetection.Refinement

variable {K V I J : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The constraints of a single paired permutation test. -/
def Match (L : J → V →ₗ[K] K) (π τ : J → Equiv.Perm I) (X Y : I → V) : Prop :=
  ∀ j i, L j (Y i) = L j (X (π j i)) ∧ L j (Y i) = L j (X (τ j i))

/-- The exponent difference between the two tables in a matching term. -/
def defect [Fintype I] (Q : QuadraticForm K V) (X Y : I → V) : K :=
  (∑ i, Q (X i)) - ∑ i, Q (Y i)

end PhaseDetection.Refinement
