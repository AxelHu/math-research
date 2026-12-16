import Mathlib.Data.Nat.Log
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith

/-!
The common deletion at the end of the all-places construction.
The finite sets of bad labels are the deterministic inputs obtained
after fixing a realization and the starting level of each coordinate.
-/

namespace SidonPlaces
open Finset

variable (D : ℕ → Finset ℕ)

/-- Cumulative deleted labels. Shell k has upper end 2^k. -/
def removed : ℕ → Finset ℕ
  | 0 => D 0
  | k+1 => removed k ∪ D (k+1)

theorem in_removed {i k j : ℕ} (h : j ≤ k) (hi : i ∈ D j) :
    i ∈ removed D k := by
  induction k with
  | zero =>
    have eq : j = 0 := by omega
    subst j
    exact hi
  | succ k ih =>
    rw [removed]
    rcases Nat.eq_or_lt_of_le h with rfl | hlt
    · exact mem_union_right _ hi
    · exact mem_union_left _ (ih (by omega))

theorem removed_card (cost : ∀ k : ℕ, 8*(D k).card ≤ 2^k) (k : ℕ) :
    8*(removed D k).card ≤ 2*2^k := by
  induction k with
  | zero =>
    rw [removed]
    have := cost 0
    omega
  | succ k ih =>
    rw [removed,pow_succ]
    have h := cost (k+1)
    rw [pow_succ] at h
    have := card_union_le (removed D k) (D (k+1))
    omega

/-- A dyadic majorant smaller than twice the argument. -/
theorem band {n : ℕ} (hn : 0 < n) : ∃ k : ℕ, n ≤ 2^k ∧ 2^k < 2*n := by
  let P (k : ℕ) := n ≤ 2^k
  have ex : ∃ k, P k := ⟨n, Nat.lt_two_pow_self.le⟩
  generalize he : Nat.find ex = k
  have h : n ≤ 2^k := he ▸ Nat.find_spec ex
  refine ⟨k,h,?_⟩
  cases k with
  | zero => simp; omega
  | succ k =>
    have hk : ¬P k := Nat.find_min ex (by omega)
    change ¬ n ≤ 2^k at hk
    rw [pow_succ]
    omega

/-- The retained set is the complement of the union of *all* bad
sets. Every initial interval [1,2n] contains at least n retained entries. -/
theorem survivors (locality : ∀ k, ∀ i ∈ D k, 2^k < 2*i)
    (cost : ∀ k : ℕ, 8*(D k).card ≤ 2^k) (n : ℕ) (hn : 0 < n) :
    ∃ A : Finset ℕ, n ≤ A.card ∧ ∀ i ∈ A, 0 < i ∧ i ≤ 2*n ∧ ∀ j, i ∉ D j := by
  obtain ⟨k,hk,small⟩ := band (show 0 < 2*n by omega)
  refine ⟨Ioc 0 (2*n) \ removed D k,?_,?_⟩
  · have h := le_card_sdiff (removed D k) (Ioc 0 (2*n))
    rw [Nat.card_Ioc] at h
    have := removed_card D cost k
    omega
  · intro i hi
    obtain ⟨hpos,hr⟩ := mem_sdiff.mp hi
    obtain ⟨il,ih⟩ := mem_Ioc.mp hpos
    refine ⟨il,ih,?_⟩
    intro j hj
    apply hr
    apply in_removed D _ hj
    by_contra! h
    have low : 2^(k+1) ≤ (2:ℕ)^j := Nat.pow_le_pow_right (by omega) h
    rw [pow_succ] at low
    have := locality j i hj
    omega

/-- Every uncancelled comparison has a surviving final index. Thus any
bound certified by deleting final indices holds simultaneously at
arbitrarily many coordinates, with no common starting level required. -/
theorem common_bound {V : Type*} (start : V → ℕ) (bad : V → Finset ℕ → Prop)
    (mark : ∀ v A i k, bad v A → i ∈ A → (∀ j ∈ A, j ≤ i) →
      2^k < 2*i → i ≤ 2^k → start v ≤ k → i ∈ D k)
    {A : Finset ℕ} (survive : ∀ i ∈ A, ∀ k, i ∉ D k)
    {i : ℕ} (hi : i ∈ A) (maxi : ∀ j ∈ A, j ≤ i) (v : V) (large : 2^(start v) ≤ i) :
    ¬ bad v A := by
  intro h
  have pos : 0 < i := (Nat.two_pow_pos _).trans_le large
  obtain ⟨k,ik,ki⟩ := band pos
  have le : start v ≤ k := by
    by_contra! hh
    have lt : (2:ℕ)^k < 2^(start v) := Nat.pow_lt_pow_right (by omega) hh
    omega
  exact survive i hi k (mark v A i k h hi maxi ki ik le)

/-- Sorting within equal square-root bands moves the surviving
initial segment into [1,8n], so all dyadic tests use levels below 16n. -/
theorem after_sort {i j n u k : ℕ}
    (ij : i ≤ u^2) (ju : (u-1)^2 < j) (jn : j ≤ 2*n)
    (bandUpper : 2^k < 2*i) :
    i ≤ 8*n ∧ 2^k < 16*n := by
  have r : u^2 ≤ 4*j := by
    rcases le_or_gt u 1 with hu|hu
    · have : u^2 ≤ 1^2 := Nat.pow_le_pow_left hu _
      omega
    · have e : u = u-1+1 := by omega
      have large : 1 ≤ u-1 := by omega
      nlinarith
  omega

end SidonPlaces
