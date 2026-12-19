import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

/-! The binomial cycle entries of Section 2 and their sum. -/
namespace EllipticTraces
open Finset

def cycle (m : ℕ) : ℕ → ℕ
  | 0 => 1
  | q+1 => (m-(q+1)).choose (q+1) + (m-(q+1)-1).choose q

@[simp] theorem cycle_zero (m : ℕ) : cycle m 0 = 1 := rfl

theorem cycle_zero_above {m q : ℕ} (hm : 2 ≤ m) (hq : m < 2*q) : cycle m q = 0 := by
  cases q with
  | zero => omega
  | succ q =>
    rw [cycle, Nat.choose_eq_zero_of_lt (show m-(q+1) < q+1 by omega),
      Nat.choose_eq_zero_of_lt (show m-(q+1)-1 < q by omega)]

theorem cycle_support {m q : ℕ} (hm : 2 ≤ m) : 0 < cycle m q ↔ 2*q ≤ m := by
  constructor
  · intro h
    by_contra! hx
    rw [cycle_zero_above hm hx] at h
    exact Nat.lt_irrefl 0 h
  · intro h
    cases q with
    | zero => simp
    | succ q =>
      exact Nat.add_pos_left (Nat.choose_pos (show q+1 ≤ m-(q+1) by omega)) _

theorem boundary {q : ℕ} (hq : 0 < q) : cycle (2*q) q = 2 := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
  rw [cycle, show 2*(n+1)-(n+1) = n+1 by omega]
  simp

/-- Clearing the denominator includes the even middle layer. -/
theorem quotient {m q : ℕ} (hq : 0 < q) (h : 2*q ≤ m) :
    q * cycle m q = m * (m-q-1).choose (q-1) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
  obtain ⟨a,ha⟩ : ∃ a, m = a+1+(n+1) := ⟨m-(n+1)-1, by omega⟩
  subst m
  rw [cycle, Nat.add_sub_cancel, Nat.add_sub_cancel, Nat.succ_sub_one]
  rw [Nat.mul_add, Nat.mul_comm n.succ, ← Nat.add_one_mul_choose_eq]
  rw [Nat.succ_eq_add_one n]
  ring

theorem recurrence (m q : ℕ) (hm : 2 ≤ m) :
    cycle (m+2) (q+1) = cycle (m+1) (q+1) + cycle m q := by
  cases q with
  | zero => simp [cycle]
  | succ q =>
    by_cases h : q+2 ≤ m
    · obtain ⟨a,ha⟩ : ∃ a, m = a+(q+2) := ⟨m-(q+2), by omega⟩
      subst m
      rw [cycle, cycle, cycle, show a+(q+2)+2-(q+1+1) = a+2 by omega,
        show a+(q+2)+1-(q+1+1) = a+1 by omega, show a+(q+2)-(q+1) = a+1 by omega]
      rw [show a+2-1 = a+1 by omega, Nat.add_sub_cancel]
      simp only [Nat.choose_succ_succ, Nat.succ_eq_add_one]
      omega
    · rw [cycle_zero_above (by omega) (by omega), cycle_zero_above (m := m+1) (by omega)
        (by omega), cycle_zero_above hm (by omega)]

def lucas (m : ℕ) : ℕ := Nat.fib (m+1) + Nat.fib (m-1)

theorem lucas_step (m : ℕ) (hm : 1 ≤ m) :
    lucas (m+2) = lucas (m+1) + lucas m := by
  obtain ⟨a,rfl⟩ : ∃ a, m = a+1 := ⟨m-1, by omega⟩
  simp only [lucas, show a+1+2-1 = a+2 by omega, Nat.add_sub_cancel, Nat.fib_add_two]
  omega

def count (m : ℕ) := ∑ q ∈ range (m+1), cycle m q

theorem truncated (m n : ℕ) (hm : 2 ≤ m) (hn : m < 2*n) :
    ∑ q ∈ range n, cycle m q = count m := by
  have stable (k : ℕ) (hk : m < 2*k) (l : ℕ) (hl : k ≤ l) :
      ∑ q ∈ range k, cycle m q = ∑ q ∈ range l, cycle m q := by
    apply sum_subset (range_mono hl)
    intro i _ hi
    rw [mem_range] at hi
    exact cycle_zero_above hm (by omega)
  unfold count
  rcases le_total n (m+1) with h|h
  · exact stable n hn _ h
  · exact (stable (m+1) (by omega) _ h).symm

theorem count_step (m : ℕ) (hm : 2 ≤ m) :
    count (m+2) = count (m+1) + count m := by
  conv =>
    lhs
    unfold count
  rw [sum_range_succ', sum_congr rfl (fun q _ => recurrence m q hm), sum_add_distrib,
    truncated m (m+2) hm (by omega), ← truncated (m+1) (m+2+1) (by omega) (by omega),
    sum_range_succ' (cycle (m+1)) (m+2)]
  simp only [cycle_zero]
  omega

theorem count_lucas (m : ℕ) (hm : 2 ≤ m) : count m = lucas m := by
  induction m using Nat.twoStepInduction with
  | zero | one => omega
  | more m ih ih' =>
    rcases m with _ | _ | m
    · decide +kernel
    · decide +kernel
    rw [count_step _ (by omega), ih' (by omega), ih (by omega)]
    exact (lucas_step (m+1+1) (by omega)).symm

end EllipticTraces
