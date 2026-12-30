module
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Algebra.Polynomial.Taylor

/-!
# Orders along a prime on the open chart of the four-index corner
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace FusionMinors

open Finset
open scoped Classical

namespace Chart

open Polynomial

variable {R : Type*} [CommRing R]

theorem reverse_monomial (l : ℕ) :
    reflect l ((X : R[X]) ^ l) = 1 := by
  ext n
  rw [coeff_reflect, coeff_X_pow, coeff_one]
  have same : revAt l n = l ↔ n = 0 := by
    constructor
    · intro hn
      rw [← revAt_invol (N := l) (i := n), hn, revAt_le (le_refl l), Nat.sub_self]
    · intro hn
      rw [hn, revAt_le (Nat.zero_le l), Nat.sub_zero]
  simp [same]

/-- On the chart where the lower left entry is invertible, leave the
one dependent coordinate T free and set the others to their generic
rank-one values. Its required value is a. Homogenizing p(a+1/z)
to total degree N is reversal of the Taylor polynomial at a. -/
def line (a : R) (p : R[X]) (N : ℕ) := reflect N (taylor a p)

theorem leading {a : R} {q : R[X]} (n : ℕ) :
    (line a q n).coeff n = q.eval a := by
  unfold line
  rw [coeff_reflect, revAt_le (le_refl n), Nat.sub_self, taylor_coeff_zero]

theorem strip {a : R} {q : R[X]} {n : ℕ} (hn : q.natDegree ≤ n) (l : ℕ) :
    line a ((X-C a)^l * q) (l+n) = line a q n := by
  unfold line
  rw [taylor_mul, taylor_pow, taylor_X_sub_C,
    reflect_mul _ _ (natDegree_X_pow_le l)
      (show (taylor a q).natDegree ≤ n by rw [natDegree_taylor]; exact hn),
    reverse_monomial, one_mul]

theorem exact_degree {a : R} {q : R[X]} {n : ℕ}
    (hn : q.natDegree ≤ n) (h : q.eval a ≠ 0) (l : ℕ) :
    (line a ((X-C a)^l * q) (l+n)).natDegree = n := by
  rw [strip hn]
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · unfold line
    exact le_trans natDegree_reflect_le (by rw [natDegree_taylor]; omega)
  · rw [leading n]
    exact h

theorem forced {a : R} {q : R[X]} {n r : ℕ}
    (hn : q.natDegree ≤ n) (h : q.eval a ≠ 0) (l : ℕ)
    (bound : (line a ((X-C a)^l * q) (l+n)).natDegree ≤ r) :
    l+n-r ≤ l := by
  rw [exact_degree hn h] at bound
  omega

variable {K : Type*} [Field K]

/-- With generic first column and last row, the remaining entry of the
rank-one chart is uniquely determined. -/
theorem quadric {z31 z32 z41 z42 : K} (hu : z41 ≠ 0) :
    z31*z42-z32*z41 = 0 ↔ z32 = z31*z42/z41 := by
  rw [eq_div_iff hu, sub_eq_zero, eq_comm]

/-- On this chart the prime determinant and the parameter in the Taylor
test are associates, also after taking any power. -/
theorem associates {x y z : K} (hy : y ≠ 0) (p : K[X]) (l : ℕ) :
    (C (x*z) - X * C y)^l ∣ p ↔ (X - C (x*z/y))^l ∣ p := by
  have eq : C (x*z) - X * C y = C (-y) * (X - C (x*z/y)) := by
    rw [map_neg, neg_mul, mul_sub, ← map_mul, mul_div_cancel₀ _ hy, neg_sub,
      mul_comm X (C y)]
  rw [eq, mul_pow]
  have u : IsUnit ((C (-y))^l : K[X]) :=
    (isUnit_C.mpr (isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr hy))).pow l
  constructor
  · exact fun h => dvd_trans (dvd_mul_left _ _) h
  · intro h
    apply dvd_trans _ h
    simpa using mul_dvd_mul (show (C (-y))^l ∣ (1 : K[X]) from u.dvd) (dvd_refl ((X - C (x*z/y))^l))

end Chart

end FusionMinors

end
end CommutingLifts
