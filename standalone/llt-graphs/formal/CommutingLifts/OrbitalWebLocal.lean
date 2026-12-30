module
public import CommutingLifts.WheelBoundHecke

/-!
# Exchange of two endpoints in the weighted link-pattern polynomials
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace OrbitalWeb

open Finset
open scoped Classical

namespace Local

open WheelBound.Hecke
variable {R : Type*} [CommRing R]

/-- Numerator of the difference between a Hecke transform and its input. -/
def diff (q x y a b : R) := step q x y a b - (x-y)*a

theorem factor (q x y a b : R) :
    diff q x y a b = (y-q*x)*(a-b) := by
  unfold diff step
  ring

theorem disjoint (q x y a b l r : R) :
    diff q x y ((x-a*l)*(r-b*y)) ((y-a*l)*(r-b*x)) =
      (x-y)*(y-q*x)*(r-(a*b)*l) := by
  rw [factor]
  ring

/-- Two left endpoints, with the inner weight b and outer weight b c. -/
theorem opens (q x y b c z w : R) :
    diff q x y ((w-(b*c)*x)*(z-b*y)) ((w-(b*c)*y)*(z-b*x)) =
      (x-y)*b*(y-q*x)*(w-c*z) := by
  rw [factor]
  ring

theorem closes (q x y b c z w : R) :
    diff q x y ((x-b*z)*(y-(b*c)*w)) ((y-b*z)*(x-(b*c)*w)) =
      (x-y)*b*(y-q*x)*(z-c*w) := by
  rw [factor]
  ring

theorem looseLeft (q x y b z : R) :
    diff q x y (z-b*y) (z-b*x) = (x-y)*b*(y-q*x) := by
  rw [factor]
  ring

theorem looseRight (q x y a l : R) :
    diff q x y (x-a*l) (y-a*l) = (x-y)*(y-q*x) := by
  rw [factor]
  ring

theorem arc (q x y a : R) :
    diff q x y ((y-q*x)*a) ((x-q*y)*a) =
      -(1+q)*(x-y)*((y-q*x)*a) := by
  unfold diff
  rw [anti]
  ring

theorem looseBoth (q x y : R) : diff q x y 1 1 = 0 := by
  rw [factor]
  ring

/-- Moving a whole short arc through a closing endpoint. -/
theorem slide (q x y z l a : R) :
    step q y z ((x-a*l)*(z-q*y) + (y-q*x)*(z-a*q*l))
        ((x-a*l)*(y-q*z) + (z-q*x)*(y-a*q*l)) =
      (y-z)*(y-q*x)*(z-a*q*l) := by
  unfold step
  ring

theorem crossing (x y z w : R) :
    (z-x)*(w-y) = (y-x)*(w-z) + (w-x)*(z-y) := by
  ring

end Local

end OrbitalWeb

end
end CommutingLifts
