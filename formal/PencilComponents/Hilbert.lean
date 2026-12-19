import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Tactic.NormNum

/-! Summation and support of the graded dimensions in Section 5. -/
namespace PencilComponents
open Finset

def entry (L q : ℕ) : ℕ := (L+2-q).choose q

theorem entry_pos (L q : ℕ) : 0 < entry L q ↔ 2*q ≤ L+2 := by
  by_cases h : q ≤ L+2-q
  · exact iff_of_true (Nat.choose_pos h) (by omega)
  · unfold entry
    rw [Nat.choose_eq_zero_of_lt (lt_of_not_ge h)]
    omega

/-- The sum is already complete at the middle index. -/
theorem total (L : ℕ) :
    ∑ q ∈ range ((L+2)/2+1), entry L q = Nat.fib (L+3) := by
  rw [Nat.fib_succ_eq_sum_choose (L+2)]
  calc
    _ = ∑ q ∈ range (L+2+1), entry L q := by
      apply sum_subset (range_mono (by omega))
      intro q _ hq
      rw [mem_range] at hq
      exact Nat.eq_zero_of_not_pos (fun hp => by have := (entry_pos L q).mp hp; omega)
    _ = _ := by
      apply Finset.sum_bij' (fun q _ => (L+2-q,q)) (fun p _ => p.2)
      · intro q hq
        rw [mem_range] at hq
        rw [mem_antidiagonal]
        exact Nat.sub_add_cancel (by omega)
      · intro p hp
        rw [mem_antidiagonal] at hp
        rw [mem_range]
        omega
      · exact fun _ _ => rfl
      · intro p hp
        rw [mem_antidiagonal] at hp
        exact Prod.ext (by dsimp; omega) rfl
      · exact fun _ _ => rfl

def hilbert (d e : ℕ) : List ℕ :=
  let L := e*(2*d+e)
  (List.range ((L+2)/2+1)).map (entry L)

theorem hilbert_length (d e : ℕ) :
    (hilbert d e).sum = Nat.fib (e*(2*d+e)+3) := by
  have eq (n L : ℕ) :
      ((List.range n).map (entry L)).sum = ∑ q ∈ range n, entry L q := by
    induction n with
    | zero => simp
    | succ n ih => simp [List.range_succ, sum_range_succ, ih]
  exact (eq _ _).trans (total _)

theorem examples :
    hilbert 1 1 = [1,4,3] ∧ hilbert 2 1 = [1,6,10,4] ∧
    hilbert 3 1 = [1,8,21,20,5] ∧ hilbert 1 2 = [1,9,28,35,15,1] := by
  decide +kernel

end PencilComponents
