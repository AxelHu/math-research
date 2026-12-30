module
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Int.Order.Basic

/-!
# Contractions at a pair of balls with disjoint interiors
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace FusionMinors

open Finset
open scoped Classical

namespace Balls

/-- Compare two shortcuts without assuming the underlying triangle
inequalities. A term visiting a center twice cannot improve the minimum. -/
def shortcut (d a b k : ℤ) : ℤ := min d (a+b-2*k)

theorem exchange (d a b c e z r s : ℤ) (h : r+s ≤ z) :
    shortcut (shortcut d a b r) (shortcut c a z r) (shortcut e z b r) s =
      shortcut (shortcut d c e s) (shortcut a c z s) (shortcut b z e s) r := by
  unfold shortcut
  omega

theorem at_center (a b z r s : ℤ) (h : r+s ≤ z) :
    shortcut (a-r) (z-r) (shortcut b z a r) s = shortcut a z b s - r := by
  unfold shortcut
  omega

theorem absorb (d a b k r : ℤ) (hk : 0 ≤ k) :
    shortcut (shortcut d a b r) (a-r) (b-r) k = shortcut d a b (k+r) := by
  unfold shortcut
  omega

end Balls

end FusionMinors

end
end CommutingLifts
