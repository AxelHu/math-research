import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Int

/-! Valuation inequalities and the signed global count. Charge l is 2 λ.
The local orders k and j need not be nonnegative. -/
namespace VerticalQuintic

theorem top_mixed (v r i p q b : ℤ)
    (hv : 2*r-b < 2*v) (hi : i + b ≤ r) (hp : v-i ≤ p) (hq : 2*b+v-i ≤ q) :
    b < 2*p ∧ 5*b < 2*q ∧ 2*b < p+q+i-r := by omega

theorem signed (l f j k u contact G V phi : ℤ)
    (fu : 0 ≤ u) (fk : 0 ≤ 2*k+u) (wl : l=j-2*k-u) (ct : contact=f+j-k)
    (a : 4*contact ≤ j+2*u+phi)
    (b : 4*contact ≤ 2*j+2*u+min (8*G) (2*V)) :
    l+f ≤ contact ∧ l+2*f ≤ 4*G ∧ l+2*f ≤ V ∧ 3*l+4*f ≤ phi := by omega

variable {I : Type*} [Fintype I]

theorem positivity {d y g D k c a : ℤ} (ha : 0 < a) (hc : 0 ≤ c)
    (hD : 0 ≤ D) (ny : 0 ≤ y) (cs : c=2*d-4*y-2*a-k)
    (lt : 4*d+D < 5*d-4*y-g) :
    c < 2*(3*d-4*y-g-a-k)-D := by omega

theorem full {d y g D k c a : ℤ} (l C Y : I → ℤ)
    (ny : 0 ≤ y) (nD : 0 ≤ D) (ha : 0 < a)
    (cs : c=2*d-4*y-2*a-k)
    (charges : ∀ i, 6*l i ≤ 3*C i+8*Y i)
    (sl : ∑ i, l i = 2*(3*d-4*y-g-a-k)-D)
    (sc : ∑ i, C i = 4*c) (sy : ∑ i, Y i = 4*y) :
    5*d-4*y-g ≤ 4*d+D := by
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => charges i)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum, sl, sc, sy] at h
  omega

theorem missing {d y g D k c a : ℤ} (l f C Y : I → ℤ)
    (ny : 0 ≤ y) (ha : 0 < a) (cs : c=2*d-4*y-2*a-k) (bound : c ≤ d)
    (charges : ∀ i, 3*(l i+f i) ≤ 3*C i+8*Y i)
    (sl : ∑ i, l i = 2*(3*d-4*y-g-a-k)-D) (sf : ∑ i, f i = g)
    (sc : ∑ i, C i = 3*c) (sy : ∑ i, Y i = y) :
    5*d-4*y-g ≤ 4*d+D := by
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => charges i)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, sl, sf, sc, sy] at h
  omega

end VerticalQuintic
