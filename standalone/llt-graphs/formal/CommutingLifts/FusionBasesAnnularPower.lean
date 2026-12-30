module
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Tactic.Ring

/-!
# The two highest powers in the annular elimination step
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace FusionBases

open Finset
open scoped Classical

namespace Annular

variable {R : Type*} [CommRing R] {p q : R} {a b : ℕ}

/-- All terms above the top bidegree vanish, over any commutative ring. -/
theorem longer (hp : p^(a+1) = 0) (hq : q^(b+1) = 0) :
    (p+q)^(a+b+1) = 0 := by
  rw [add_pow]
  apply sum_eq_zero
  intro i hi
  by_cases h : a < i
  · rw [pow_eq_zero_of_le h hp, zero_mul, zero_mul]
  · have h' : b+1 ≤ a+b+1-i := by omega
    rw [pow_eq_zero_of_le h' hq, mul_zero, zero_mul]

theorem top (hp : p^(a+1) = 0) (hq : q^(b+1) = 0) :
    (p+q)^(a+b) = p^a * q^b * (↑((a+b).choose a) : R) := by
  rw [add_pow, sum_eq_single_of_mem a (mem_range.mpr (by omega))]
  · rw [show a+b-a = b by omega]
  · intro i hi ne
    by_cases h : a < i
    · rw [pow_eq_zero_of_le h hp, zero_mul, zero_mul]
    · have h' : b+1 ≤ a+b-i := by omega
      rw [pow_eq_zero_of_le h' hq, mul_zero, zero_mul]

theorem penultimate (ha : 1 ≤ a) (hp : p^(a+1) = 0) (hq : q^(b+1) = 0) :
    p * (p+q)^(a+b-1) = p^a * q^b * (↑((a+b-1).choose (a-1)) : R) := by
  rw [add_pow, mul_sum, sum_eq_single_of_mem (a-1) (mem_range.mpr (by omega))]
  · rw [← mul_assoc p, ← mul_assoc p, ← pow_succ', show a-1+1 = a by omega,
      show a+b-1-(a-1) = b by omega]
  · intro i hi ne
    rw [← mul_assoc p, ← mul_assoc p, ← pow_succ']
    by_cases h : a ≤ i
    · rw [pow_eq_zero_of_le (show a+1 ≤ i+1 by omega) hp, zero_mul, zero_mul]
    · have h' : b+1 ≤ a+b-1-i := by omega
      rw [pow_eq_zero_of_le h' hq, mul_zero, zero_mul]

theorem top_ratio (ha : 1 ≤ a) (hp : p^(a+1) = 0) (hq : q^(b+1) = 0) :
    (↑(a+b) : R) * (p * (p+q)^(a+b-1)) = (a : R) * (p+q)^(a+b) := by
  have eq := Nat.add_one_mul_choose_eq (a+b-1) (a-1)
  rw [show a+b-1+1 = a+b by omega, show a-1+1 = a by omega] at eq
  have cast := congrArg (fun z : ℕ => (↑z : R)) eq
  simp only [Nat.cast_mul] at cast
  rw [penultimate ha hp hq, top hp hq]
  calc
    _ = p^a * q^b * ((↑(a+b) : R) * ↑((a+b-1).choose (a-1))) := by ring
    _ = _ := by rw [cast]; ring

/-- The coefficient of X disappears after passage to the degree-one
piece over the remaining variables, in characteristic zero over a field. -/
theorem drop_two {X U V : R} (ha : 1 ≤ a)
    (hp : (U-X)^(a+1) = 0) (hq : (X-V)^(b+1) = 0) :
    ((a : R) + b) * (X * (U-V)^(a+b-1)) =
      ((b : R) * U + (a : R) * V) * (U-V)^(a+b-1) := by
  have eq := top_ratio ha hp hq
  rw [show U-X+(X-V) = U-V by ring, Nat.cast_add] at eq
  have pe : (U-V)^(a+b) = (U-V)^(a+b-1) * (U-V) := by
    rw [← pow_succ, show a+b-1+1 = a+b by omega]
  rw [pe] at eq
  calc
    _ = ((a : R) + b) * (U * (U-V)^(a+b-1)) -
        ((a : R) + b) * ((U-X) * (U-V)^(a+b-1)) := by ring
    _ = _ := by rw [eq]; ring

end Annular

end FusionBases

end
end CommutingLifts
