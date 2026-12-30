module
public import CommutingLifts.DoubleMarkWeighted

/-!
# Weight cancellation in the divisor resolution and the mixed exterior array
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace DoubleMark

open Finset
open scoped Classical

namespace Euler
variable {R : Type*} [CommRing R]

/-- The two vertical coordinates convert the unmarked character t into its inverse. -/
theorem vertical (t s : R) (h : t*s = 1) : t + (1-t)*(1+s) = s := by
  linear_combination -h

/-- b, c are the two added same-residue ratios on the inner interval.
s is the ratio of the two middle variables in reverse order. -/
theorem divisor (b c s B : R) :
    (s - s*c - s*b + s*b*c)*B = s*((1-b)*(1-c)*B) := by
  ring

/-- e, f stand for E₋ and F₋; h is the divisor ideal divided by θ. -/
def before (A e f h u v g θ : R) : R :=
  let E := e + u*A
  let F := f + v*A
  let H := g*(A-θ*h) + g*h + v*e + u*f + g*θ*A
  A - E - F + u*e + v*f + H - g*(E+F) + g^2*A

def correction (A e f h u v g θ : R) : R :=
  let E' := (e + u*A) - u*h - θ*e
  let F' := (f + v*A) - v*h - θ*f
  g*((1+g)*(A-θ*h) - E' - F')

theorem factor (A e f h u v g θ : R) (he : g*θ = u*v) :
    before A e f h u v g θ - correction A e f h u v g θ =
      (1-u)*(1-v)*(A - e - f + g*h) := by
  unfold before correction
  dsimp
  linear_combination (A - e - f + g*h) * he

theorem four (A u v g θ a b s : R) (he : g*θ = u*v) (hs : g*s = a*b) :
    before A (a*A) (b*A) (s*A) u v g θ - correction A (a*A) (b*A) (s*A) u v g θ =
      (1-u)*(1-v)*(1-a)*(1-b)*A := by
  rw [factor _ _ _ _ _ _ _ _ he, ← mul_assoc g, hs]
  ring

end Euler

end DoubleMark

end
end CommutingLifts
