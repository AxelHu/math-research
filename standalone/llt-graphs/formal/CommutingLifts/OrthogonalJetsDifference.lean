module
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Ring

/-!
# Divided differences and the diagonal substitution on a pair of blocks
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace OrthogonalJets

open Finset
open scoped Classical

namespace Difference

open Polynomial

variable {S : Type*} [CommRing S]

def power (r : ℕ) (x y : S) := ∑ i ∈ range r, x ^ i * y ^ (r-1-i)

def divided (f : S[X]) (x y : S) :=
  ∑ i ∈ range (f.natDegree+1), f.coeff i * power i x y

theorem identity (f : S[X]) (x y : S) :
    divided f x y * (x-y) = f.eval x - f.eval y := by
  rw [divided, sum_mul, eval_eq_sum_range, eval_eq_sum_range, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [mul_assoc, power, geom_sum₂_mul, mul_sub]

theorem descends {x y : S} (f : S[X]) (hx : f.eval x = 0) (hy : f.eval y = 0) :
    divided f x y * (x-y) = 0 := by
  rw [identity, hx, hy, sub_self]

theorem translate {u x y : S} (hu : u * (x-y) = 0) (p : S[X]) :
    u * p.eval x = u * p.eval y := by
  apply sub_eq_zero.mp
  rw [← mul_sub, ← identity, mul_left_comm, hu, mul_zero]

theorem block {x y : S} {r d e : ℕ}
    (hx : x ^ (r-d) = 0) (hy : y ^ (r-e) = 0) (p : S[X]) :
    power r x y * p.eval x = power r x y * p.eval y := by
  apply translate
  rw [power, geom_sum₂_mul, pow_eq_zero_of_le (Nat.sub_le r d) hx,
    pow_eq_zero_of_le (Nat.sub_le r e) hy, sub_self]

theorem top_coefficient {r d : ℕ} (hd : d < r) (y z : S) :
    (∑ i ∈ range r, if i = r-d-1 then y ^ (r-1-i) * z else 0) = y ^ d * z := by
  rw [sum_ite_eq', ite_eq_left (mem_range.mpr (by omega)), show r-1-(r-d-1) = d by omega]

end Difference

end OrthogonalJets

end
end CommutingLifts
