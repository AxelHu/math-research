import EvenCotangentTop.SevenCheck
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-! Packed multiplication has no carries, including into the chosen digit. -/
open Finset

namespace EvenCotangentTop.Seven

theorem packed_sum (x : Nat) (Y : Rows) (n : Nat) :
    packed x Y n = ∑ k ∈ range n, digit x k * Y k := by
  induction n with
  | zero => simp [packed]
  | succ n ih => rw [packed, ih, sum_range_succ]

theorem split_sum (x : Nat) (Y : Rows) (n b : Nat) :
    (∑ k ∈ range n, digit x k * Y k) =
    (∑ k ∈ range n, digit x k * (Y k % b)) +
      b * ∑ k ∈ range n, digit x k * (Y k / b) := by
  rw [mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro k _
  calc
    _ = digit x k * (Y k % b + b * (Y k / b)) := by rw [Nat.mod_add_div]
    _ = _ := by ring

theorem entry_bound {X : Rows} (test : every (entryTest X) 48 = true)
    {i k : Nat} (hi : i < 48) (hk : k < 48) : digit (X i) k ≤ 6 := by
  have row := (every_iff _ _).mp test i hi
  unfold entryTest at row
  exact of_decide_eq_true ((every_iff _ _).mp row k hk)

theorem small_bound {Y : Rows} (test : every (smallTest Y) 48 = true)
    {k j : Nat} (hk : k < 48) (hj : j < 48) :
    digit (Y k) j ≤ 6 ∧ (Y k % radix^j) * 512 < radix^j := by
  have row := (every_iff _ _).mp test k hk
  unfold smallTest at row
  exact of_decide_eq_true ((every_iff _ _).mp row j hj)

theorem digit_packed {X Y : Rows} (smallX : every (entryTest X) 48 = true)
    (smallY : every (smallTest Y) 48 = true)
    {i j : Nat} (hi : i < 48) (hj : j < 48) :
    digit (packed (X i) Y 48) j =
      ∑ k ∈ range 48, digit (X i) k * digit (Y k) j := by
  let b := radix ^ j
  have hb : 0 < b := Nat.pow_pos (show 0 < radix by decide)
  have hrem : (∑ k ∈ range 48, digit (X i) k * (Y k % b)) * 512 ≤
      48 * (6 * b) := by
    rw [sum_mul]
    calc
      _ ≤ ∑ _k ∈ range 48, 6 * b := by
        apply sum_le_sum
        intro k hk
        rw [Nat.mul_assoc]
        exact Nat.mul_le_mul (entry_bound smallX hi (mem_range.mp hk))
          (small_bound smallY (mem_range.mp hk) hj).2.le
      _ = _ := by simp
  have hr : (∑ k ∈ range 48, digit (X i) k * (Y k % b)) < b := by omega
  have hdot : (∑ k ∈ range 48, digit (X i) k * digit (Y k) j) ≤ 48 * (6 * 6) := by
    calc
      _ ≤ ∑ _k ∈ range 48, 6 * 6 := by
        apply sum_le_sum
        intro k hk
        exact Nat.mul_le_mul (entry_bound smallX hi (mem_range.mp hk))
          (small_bound smallY (mem_range.mp hk) hj).1
      _ = _ := by simp
  have hd : (∑ k ∈ range 48, digit (X i) k * digit (Y k) j) < radix :=
    lt_of_le_of_lt hdot (by decide)
  change packed (X i) Y 48 / b % radix = _
  rw [packed_sum, split_sum _ Y _ b, Nat.add_mul_div_left _ _ hb,
    Nat.div_eq_of_lt hr, Nat.zero_add]
  have hq := split_sum (X i) (fun k => Y k / b) 48 radix
  rw [hq, Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt hd

theorem congruent {i j : Nat} (hi : i < 48) (hj : j < 48) :
    (∑ k ∈ range 48, digit (preRows i) k * digit (minorRows k) j) % 7 =
    (∑ k ∈ range 48, digit (lowerRows i) k * digit (upperRows k) j) % 7 := by
  rw [← digit_packed preBound minorBound hi hj, ← digit_packed lowBound upBound hi hj]
  have row := (every_iff _ _).mp packedCheck i hi
  unfold productTest at row
  exact eq_of_beq ((every_iff _ _).mp row j hj)

end EvenCotangentTop.Seven
