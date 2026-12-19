import EllipticTraces.Standard
import Mathlib.Tactic.IntervalCases

/-! Count the actual standard monomials for the indicated initial ideal.
The comparison of this ideal with the square equations is in the paper. -/
namespace EllipticTraces
open Finset

theorem base_empty (m : ℕ) : standard m 0 = {∅} := by
  ext s
  rw [mem_standard, Finset.mem_singleton, Finset.card_eq_zero]
  constructor
  · exact fun h => h.2.1
  · rintro rfl
    simp

theorem no_large_set {m q : ℕ} (h : m < q) : standard m q = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro s hs
  have sub := (mem_powersetCard.mp (mem_filter.mp hs).1)
  have := card_le_card sub.1
  rw [card_range, sub.2] at this
  omega

theorem first (q : ℕ) : (standard 2 q).card = cycle 2 q := by
  by_cases h : 2 < q
  · rw [no_large_set h, card_empty, cycle_zero_above (by decide) (by omega)]
  · have : q ≤ 2 := by omega
    interval_cases q <;> decide +kernel

theorem triangle (q : ℕ) : (standard 3 q).card = cycle 3 q := by
  by_cases h : 3 < q
  · rw [no_large_set h, card_empty, cycle_zero_above (by decide) (by omega)]
  · have : q ≤ 3 := by omega
    interval_cases q <;> decide +kernel

theorem standard_count (m : ℕ) (hm : 2 ≤ m) (q : ℕ) :
    (standard m q).card = cycle m q := by
  induction m using Nat.twoStepInduction generalizing q with
  | zero | one => omega
  | more m ih ih' =>
    rcases m with _|_|m
    · exact first q
    · exact triangle q
    cases q with
    | zero => rw [base_empty, card_singleton, cycle_zero]
    | succ q =>
      rw [standard_step _ _ (by omega), ih' (by omega), ih (by omega)]
      exact (recurrence (m+1+1) q (by omega)).symm

theorem standard_total (m : ℕ) (hm : 2 ≤ m) :
    ∑ q ∈ range (m/2+1), (standard m q).card = lucas m := by
  simp only [standard_count m hm]
  exact (truncated m (m/2+1) hm (by omega)).trans (count_lucas m hm)

theorem jacobian_total (d : ℕ) :
    ∑ q ∈ range ((6*d+9)/2+1), (standard (6*d+9) q).card = lucas (6*d+9) :=
  standard_total _ (by omega)

theorem examples :
    (List.range 8).map (cycle 15) = [1,15,90,275,450,378,140,15] ∧
    lucas 15 = 1364 ∧ lucas 21 = 24476 ∧ lucas 27 = 439204 := by
  decide +kernel

end EllipticTraces
