import SharpChain.Charge
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Rank levels and the quantities entering the lower bound for the total
mass of ordered incomparable pairs. -/

noncomputable section
namespace SharpChain

open scoped Classical

universe u
variable {α : Type u}

def level (V : Finset α) (r : α → ℕ) (i : ℕ) : Finset α :=
  V.filter fun x => r x = i

theorem mem_level {V : Finset α} {r : α → ℕ} {i : ℕ} {x : α} :
    x ∈ level V r i ↔ x ∈ V ∧ r x = i :=
  Finset.mem_filter

def levelMass (V : Finset α) (r : α → ℕ) (w : α → ℝ) (i : ℕ) : ℝ :=
  ∑ x ∈ level V r i, w x

def levelSquare (V : Finset α) (r : α → ℕ) (w : α → ℝ) (i : ℕ) : ℝ :=
  ∑ x ∈ level V r i, w x ^ 2

variable [PartialOrder α] {K : Finset α}

/-- The order of the two sums is part of the definition. -/
def crossMass (S T : Finset α) (w : α → ℝ) : ℝ :=
  ∑ x ∈ S, ∑ y ∈ T with ¬ y ≤ x ∧ ¬ x ≤ y, w x * w y

def adjacent (V : Finset α) (r : α → ℕ) (w : α → ℝ) (i : ℕ) : ℝ :=
  crossMass (level V r i) (level V r (i+1)) w

/-- Zero extension allows the same point function to be summed over different
finite supports. Its value outside `V` is never used in a level sum. -/
def upTerm (V : Finset α) (r : α → ℕ) (w : α → ℝ)
    (W : ∀ x ∈ V, Window K x) (x : α) : ℝ :=
  if hx : x ∈ V then w x * (W x hx).up r V w else 0

def downTerm (V : Finset α) (r : α → ℕ) (w : α → ℝ)
    (W : ∀ x ∈ V, Window K x) (x : α) : ℝ :=
  if hx : x ∈ V then w x * (W x hx).down r V w else 0

def upMass (V : Finset α) (r : α → ℕ) (w : α → ℝ)
    (W : ∀ x ∈ V, Window K x) (i : ℕ) : ℝ :=
  ∑ x ∈ level V r i, upTerm V r w W x

def downMass (V : Finset α) (r : α → ℕ) (w : α → ℝ)
    (W : ∀ x ∈ V, Window K x) (i : ℕ) : ℝ :=
  ∑ x ∈ level V r i, downTerm V r w W x

theorem upTerm_on {V : Finset α} {r : α → ℕ} {w : α → ℝ}
    {W : ∀ x ∈ V, Window K x} {x : α} (hx : x ∈ V) :
    upTerm V r w W x = w x * (W x hx).up r V w :=
  dif_pos hx

theorem downTerm_on {V : Finset α} {r : α → ℕ} {w : α → ℝ}
    {W : ∀ x ∈ V, Window K x} {x : α} (hx : x ∈ V) :
    downTerm V r w W x = w x * (W x hx).down r V w :=
  dif_pos hx

end SharpChain
