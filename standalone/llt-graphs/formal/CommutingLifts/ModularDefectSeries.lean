module
public import CommutingLifts.ModularDefectStep
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

/-!
# Finite Hilbert transforms of the truncated ranks
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace ModularDefect

open Finset Module
open scoped Classical

open Polynomial

variable {I : Type*} [Fintype I]

def weights (d : I → ℕ) : ℤ[X] := ∑ i, X ^ d i

def trunc (f : ℕ → ℕ) (N : ℕ) : ℤ[X] :=
  ∑ k ∈ range N, (f k : ℤ[X]) * X ^ k

def advance (f : ℕ → ℕ) (N : ℕ) : ℤ[X] := trunc (fun k => f (k+1)) N

theorem shift (f : ℕ → ℕ) (N : ℕ) :
    trunc f N - X * advance f N = (f 0 : ℤ[X]) - (f N : ℤ[X]) * X ^ N := by
  induction N with
  | zero => simp [advance, trunc]
  | succ n ih =>
    unfold advance trunc at ih ⊢
    rw [sum_range_succ,sum_range_succ (f := fun k => (f (k+1) : ℤ[X]) * X ^ k)]
    rw [pow_succ]
    linear_combination ih

theorem indicator (i N : ℕ) (hi : i < N) :
    (1 - X) * (∑ k ∈ range N, if i < k+1 then X ^ k else 0 : ℤ[X]) + X ^ N = X ^ i := by
  induction N with
  | zero => omega
  | succ n ih =>
    rw [sum_range_succ,ite_eq_left hi,pow_succ]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with h|h
    · subst n
      have hz : (∑ k ∈ range i, if i < k+1 then X ^ k else 0 : ℤ[X]) = 0 := by
        exact sum_eq_zero fun k hk => ite_eq_right (not_lt.mpr (mem_range.mp hk))
      rw [hz]
      ring
    · linear_combination ih h

theorem weight_sum (d : I → ℕ) {N : ℕ} (hi : ∀ i, d i < N) :
    weights d = (1-X)*advance (count d) N + (Fintype.card I : ℤ[X]) * X^N := by
  have aux (k : ℕ) :
      (count d (k+1) : ℤ[X]) * X^k = ∑ i, if d i < k+1 then X^k else 0 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, count]
  unfold weights advance trunc
  simp_rw [aux]
  rw [sum_comm, Finset.mul_sum]
  have eq : (Fintype.card I : ℤ[X]) * X^N = ∑ _ : I, (X : ℤ[X])^N := by
    rw [sum_const,card_univ,nsmul_eq_mul]
  rw [eq,← sum_add_distrib]
  exact sum_congr rfl fun i _ => (indicator _ _ (hi i)).symm

variable {K : Type*} [Field K] {d e : I → ℕ} (S : Step K d e)

theorem Step.weights_sub {N : ℕ} (hd : ∀ i, d i < N) (he : ∀ i, e i < N) :
    weights d - weights e =
      (1-X) * (advance S.forward N - trunc S.forward N) := by
  rw [weight_sum d hd,weight_sum e he,add_sub_add_right_eq_sub,← mul_sub]
  congr 1
  unfold advance trunc
  rw [← sum_sub_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro k _
  rw [← sub_mul,← sub_mul]
  congr 1
  apply sub_eq_sub_iff_add_eq_add.mpr
  simp only [← Nat.cast_add]
  congr 1
  have := S.change k
  omega

end ModularDefect

end
end CommutingLifts
