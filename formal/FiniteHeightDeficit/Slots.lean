import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum

/-!
The six crossing windows of the order-two example. Their endpoint
polynomial signs and the separation order of all 15 quotients are
integer certificates. No floating-point input enters these checks.
-/

namespace FiniteHeightDeficit.Six

def center : Fin 6 → ℕ := ![22824,48157,79747,125396,207652,438128]

def polynomial (n : ℤ) : ℤ :=
  let d : ℤ := 100000
  (d^6 - 21*n^2*d^4 + 35*n^4*d^2 - 7*n^6) *
    (7*d^6 - 35*n^2*d^4 + 21*n^4*d^2 - n^6)

theorem sign_change : ∀ i, polynomial (center i) * polynomial (center i + 1) < 0 := by
  decide +kernel

def loNum (i : Fin 6) := 199*center i - 100000
def loDen (i : Fin 6) := 199*100000 + center i
def hiNum (i : Fin 6) := 199*(center i+1) + 100000
def hiDen (i : Fin 6) := 199*100000 - (center i+1)

theorem positive : ∀ i, 0 < loNum i ∧ 0 < loDen i ∧ 0 < hiNum i ∧ 0 < hiDen i := by
  decide +kernel

theorem ordered : ∀ i j : Fin 6, i < j → hiNum i * loDen j < loNum j * hiDen i := by
  decide +kernel

/-- Pairs grouped by ratio, with at most two members of each group. -/
def slot : Fin 15 → Fin 6 × Fin 6 :=
  ![(2,3),(1,2),(3,4),(0,1),(4,5),(1,3),(2,4),(0,2),(3,5),
    (1,4),(0,3),(2,5),(0,4),(1,5),(0,5)]

theorem covers : ∀ i j : Fin 6, i < j → ∃ t, slot t = (i,j) := by
  decide +kernel

def lowerNum (t : Fin 15) := loNum (slot t).2 * hiDen (slot t).1
def lowerDen (t : Fin 15) := loDen (slot t).2 * hiNum (slot t).1
def upperNum (t : Fin 15) := hiNum (slot t).2 * loDen (slot t).1
def upperDen (t : Fin 15) := hiDen (slot t).2 * loNum (slot t).1

theorem separated : ∀ s t : Fin 15, s.val + 2 ≤ t.val →
    upperNum s * lowerDen t < lowerNum t * upperDen s := by
  decide +kernel

end FiniteHeightDeficit.Six
