module
public import CommutingLifts.WheelBoundGrid
public import Mathlib.Tactic.Ring

/-!
# The normalized Hecke calculation in the paired Weyl summands
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace WheelBound

open Finset
open scoped Classical

namespace Hecke

variable {R : Type*} [CommRing R]

/-- Numerator of the normalized operator at the ordered pair (x,y). -/
def step (q x y a b : R) := (1-q)*x*a + (q*x-y)*b

theorem constant (q x y a : R) :
    step q x y a a = (x-y)*a := by
  unfold step
  ring

theorem wheel (q x a b : R) (h : a = 0) :
    step q x (q*x) a b = 0 := by
  simp [step, h]

theorem exchange (q x y a b : R) :
    step q x y a b - step q x y b a =
      ((1-2*q)*x+y)*(a-b) := by
  unfold step
  ring

/-- Self-adjointness in a pair of terms of the complete symmetrizer,
with the common factors and denominators removed. -/
theorem move (q x y a b c d : R) :
    (x-q*y) * step q x y a b * c + (y-q*x) * step q y x b a * d =
      (x-q*y) * a * step q x y c d + (y-q*x) * b * step q y x d c := by
  unfold step
  ring

theorem hecke (q x y a b : R) :
    step q x y (step q x y a b) (-step q y x b a) =
      (x-y) * ((1-q)*step q x y a b + q*(x-y)*a) := by
  unfold step
  ring

theorem first (q y a b : R) : step q 0 y a b = -y*b := by
  simp [step]
theorem anti (q x y a : R) :
    step q x y ((y-q*x)*a) ((x-q*y)*a) =
      (-q)*(x-y)*((y-q*x)*a) := by
  unfold step
  ring

end Hecke

end WheelBound

end
end CommutingLifts
