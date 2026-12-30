module
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.List.Basic

/-!
# All cohomological allowances and the unique exceptional Bott shift
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace PetersonJets

namespace Bott

/-- Sign, exponent before centre correction, and allowance. -/
abbrev Term := ℤ × ℤ × ℤ

def rows : List Term :=
  [(-1, -1, 0), (-1, 0, 0), (-1, -2, 1), (-1, -1, 1), (-1, 0, 1),
   (0, 0, 0), (0, 0, 1),
   (1, 0, 0), (1, 1, 0), (1, 0, 1), (1, -1, 2)]

def combine (e f : Term) : Term :=
  let d := e.2.2 + f.2.2
  if e.1 = f.1 ∧ e.1 ≠ 0 then
    (e.2.1 - e.1, f.2.1, d)
  else
    (e.2.1 + f.2.1 - e.1 - f.1, 0, d)

/-- Subtract the divisor of the first simple-root map when necessary. -/
def shift (t : Term) : Term :=
  if t.1 = -1 ∧ t.2.1 = -1 then (t.1 + 2, t.2.1 - 1, t.2.2) else t

def neg (x : ℤ) : ℤ := if x < 0 then 1 else 0

def condition (t : Term) (i j k : ℤ) : Prop :=
  let x := t.1 + 1 - 2*i + j - k
  let y := t.2.1 + 1 + i - 2*j - k
  x = 0 ∨ y = 0 ∨ x+y = 0 ∨ neg x + neg y + neg (x+y) ≤ i+j+k+t.2.2

instance (t : Term) (i j k : ℤ) : Decidable (condition t i j k) := by
  unfold condition
  infer_instance

def passes (t : Term) : Prop :=
  ∀ i ∈ ([0,1] : List ℤ), ∀ j ∈ ([0,1] : List ℤ), ∀ k ∈ ([0,1] : List ℤ),
    condition t i j k

instance (t : Term) : Decidable (passes t) := by
  unfold passes
  infer_instance

set_option maxHeartbeats 1000000 in
theorem shifted : ∀ e ∈ rows, ∀ f ∈ rows, passes (shift (combine e f)) := by
  decide +kernel

set_option maxHeartbeats 1000000 in
theorem unshifted : ∀ e ∈ rows, ∀ f ∈ rows,
    ¬ passes (combine e f) ↔ combine e f = (-1, -1, 1) := by
  decide +kernel

theorem exception_realized :
    (-1, -2, 1) ∈ rows ∧ (-1, -1, 0) ∈ rows ∧
    combine (-1, -2, 1) (-1, -1, 0) = (-1, -1, 1) ∧
    ¬ condition (-1, -1, 1) 0 0 1 := by
  decide

end Bott

end PetersonJets

end
end CommutingLifts
