import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Int

/-! Degree summation. R is the integral charge 3R₀.
The order functions can be restricted to any common finite support. -/
namespace QuinticScales
variable {I : Type*} [Fintype I]

theorem total {H d y g a b D c : ℤ}
    (R h j k κ : I → ℤ)
    (hd : H = 5*d-4*y-g)
    (cs : c = 2*d-4*y-2*a-∑ i, k i)
    (hh : ∑ i, h i = 2*H-4*d-2*a)
    (hj : ∑ i, j i = 2*H-4*d-2*b)
    (hκ : ∑ i, κ i = D)
    (localR : ∀ i, R i = 3*(h i-2*k i-κ i)+(h i-j i)) :
    ∑ i, R i = 6*(c+d-g+a)-3*D+2*(b-a) := by
  simp only [localR,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_sub_distrib,hh,hj,hκ]
  omega

theorem primary {H d y g a D c : ℤ}
    (k : ℤ) (hD : 0 ≤ D) (ha : 0 < a)
    (hd : H = 5*d-4*y-g) (lt : 4*d+D < H)
    (cs : c = 2*d-4*y-2*a-k) :
    2*c+8*y < (2*H-4*d-2*a)-2*k-D := by omega

theorem full {H d y g a b D c : ℤ}
    (R C Y : I → ℤ)
    (hD : 0 ≤ D) (ha : 0 < a) (hb : 0 < b)
    (hd : H = 5*d-4*y-g)
    (orders : ∀ i, 2*R i ≤ 3*C i+12*Y i)
    (sr : ∑ i, R i = 6*(c+d-g+a)-3*D+2*(b-a))
    (sc : ∑ i, C i = 4*c)
    (sy : ∑ i, Y i = 4*y) :
    H ≤ 4*d+D := by
  have z := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => orders i)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum,sr,sc,sy] at z
  omega

theorem missing {H d y g a b D c : ℤ}
    (R f C Y : I → ℤ)
    (ha : 0 < a) (hb : 0 < b)
    (hd : H = 5*d-4*y-g) (le : c ≤ d)
    (orders : ∀ i, R i+3*f i ≤ 3*C i+12*Y i)
    (sr : ∑ i, R i = 6*(c+d-g+a)-3*D+2*(b-a))
    (sf : ∑ i, f i = g)
    (sc : ∑ i, C i = 3*c)
    (sy : ∑ i, Y i = y) :
    H ≤ 4*d+D := by
  have z := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => orders i)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, ← Finset.mul_sum,sr,sf,sc,sy] at z
  omega

end QuinticScales
