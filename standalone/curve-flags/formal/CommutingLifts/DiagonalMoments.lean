module
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Tactic.Ring

/-!
# Rank two localization via moments of the determinant
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Shift

open Finset

namespace Moments

variable {R : Type*} [CommRing R]

/-- The mixed moment with a binomial and an ordinary power. -/
def mixed (s : ℕ) (g : ℕ → R) (h i : ℕ) : R :=
  ∑ a ∈ range (s+1), (a.choose h : R) * (a : R)^i * g a

lemma next_choose (a h : ℕ) :
    ((h+1 : ℕ) : R) * (a.choose (h+1) : R) =
      (a.choose h : R) * ((a : R) - h) := by
  by_cases ha : h ≤ a
  · rw [← Nat.cast_sub ha, mul_comm, ← Nat.cast_mul, Nat.choose_succ_right_eq, Nat.cast_mul]
  · rw [Nat.choose_eq_zero_of_lt (show a < h+1 by omega), Nat.choose_eq_zero_of_lt
      (show a < h by omega)]
    simp

lemma recurrence (s : ℕ) (g : ℕ → R) (h i : ℕ) :
    ((h+1 : ℕ) : R) * mixed s g (h+1) i =
      mixed s g h (i+1) - (h : R) * mixed s g h i := by
  unfold mixed
  rw [mul_sum, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [← mul_assoc, ← mul_assoc, next_choose, pow_succ]
  ring

theorem mixed_dvd [Algebra ℚ R] {α : R} {s d : ℕ} {g : ℕ → R}
    (moments : ∀ i < d, α^(d-i) ∣ ∑ a ∈ range (s+1), (a : R)^i * g a)
    (h i : ℕ) : α^(d-(h+i)) ∣ mixed s g h i := by
  induction h generalizing i with
  | zero =>
    by_cases hi : i < d
    · simpa [mixed] using moments i hi
    · rw [Nat.zero_add, Nat.sub_eq_zero_of_le (by omega), pow_zero]
      exact one_dvd _
  | succ h ih =>
    have hu : IsUnit ((h.succ : ℕ) : R) := by
      rw [← map_natCast (algebraMap ℚ R)]
      exact IsUnit.map _ (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero h)))
    apply hu.dvd_mul_left.mp
    rw [recurrence, show h+1+i = h+(i+1) by omega]
    exact dvd_sub (ih (i+1))
      (((pow_dvd_pow α (show d-(h+(i+1)) ≤ d-(h+i) by omega)).trans (ih i)).mul_left _)

lemma expand_one (x y : R) {s a : ℕ} (ha : a ≤ s) (b : R) :
    x^a * y^(s-a) * b =
      ∑ h ∈ range (s+1), (x-y)^h * y^(s-h) * ((a.choose h : R) * b) := by
  conv_lhs => lhs; lhs; lhs; rw [← sub_add_cancel x y]
  rw [add_pow, sum_mul, sum_mul]
  calc
    _ = ∑ h ∈ range (a+1), (x-y)^h * y^(s-h) * ((a.choose h : R) * b) := by
      refine sum_congr rfl fun h hh => ?_
      have he : s-h = a-h+(s-a) := by have := mem_range.mp hh; omega
      rw [he, pow_add]
      ring
    _ = _ := by
      refine sum_subset (range_mono (by omega)) fun h _ hh => ?_
      rw [Nat.choose_eq_zero_of_lt (show a < h by
        have := mt mem_range.mpr hh
        omega)]
      simp

theorem diagonal [Algebra ℚ R] {x y α : R} {s d : ℕ} {g : ℕ → R}
    (moments : ∀ i < d, α^(d-i) ∣ ∑ a ∈ range (s+1), (a : R)^i * g a)
    (I : Ideal R) (hxy : x-y ∈ I) (ha : α ∈ I) :
    (∑ a ∈ range (s+1), x^a * y^(s-a) * g a) ∈ I^d := by
  have expand :
      (∑ a ∈ range (s+1), x^a * y^(s-a) * g a) =
        ∑ h ∈ range (s+1), (x-y)^h * y^(s-h) * mixed s g h 0 := by
    simp only [mixed, pow_zero, mul_one, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun a ha => expand_one x y (Nat.le_of_lt_succ (mem_range.mp ha)) (g a)
  rw [expand]
  refine Submodule.sum_mem _ fun h _ => ?_
  obtain ⟨c, hc⟩ := mixed_dvd moments h 0
  rw [Nat.add_zero] at hc
  have hm := Ideal.mul_mem_mul (Ideal.pow_mem_pow hxy h) (Ideal.pow_mem_pow ha (d-h))
  rw [← pow_add] at hm
  rw [hc, show (x-y)^h * y^(s-h) * (α^(d-h)*c) =
    (y^(s-h)*c) * ((x-y)^h * α^(d-h)) by ring]
  exact (I^d).mul_mem_left _ (Ideal.pow_le_pow_right (by omega) hm)

end Moments

end Shift

end
end CommutingLifts
