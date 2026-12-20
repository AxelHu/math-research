import DeathKernels.Simple

/-! Coordinate form of commutation with the pure death generator. -/

noncomputable section
namespace DeathKernels

open Finset

structure Rates where
  x : ℕ → ℝ
  zero : x 0 = 0
  strict : StrictMono x

namespace Rates

variable (R : Rates)

theorem pos {n : ℕ} (hn : 0 < n) : 0 < R.x n := by
  simpa only [R.zero] using R.strict hn

def gen (n j : ℕ) : ℝ :=
  (if n = j+1 then R.x n else 0) - (if n = j then R.x n else 0)

theorem lower : Lower R.gen := by
  intro n j h
  simp only [gen, if_neg h.ne, if_neg (by omega : n ≠ j+1), sub_zero]

theorem diag_gen (n : ℕ) : diag R.gen n = -R.x n := by simp [diag, gen]

theorem simple : Function.Injective (diag R.gen) := by
  intro n j e
  rw [diag_gen, diag_gen, neg_inj] at e
  exact R.strict.injective e

theorem left (K : Kernel) (n j : ℕ) :
    mul R.gen K n j = R.x n * K (n-1) j - R.x n * K n j := by
  cases n with
  | zero => simp [mul, gen, R.zero]
  | succ n =>
    simp only [mul, gen, sub_mul, sum_sub_distrib, Nat.succ.injEq,
      ite_mul, zero_mul, sum_ite_eq, mem_range, Nat.succ_sub_one]
    simp
    intro h
    omega

theorem right {K : Kernel} (h : Lower K) (n j : ℕ) :
    mul K R.gen n j = K n (j+1) * R.x (j+1) - K n j * R.x j := by
  simp only [mul, gen, mul_sub, sum_sub_distrib, mul_ite, mul_zero,
    sum_ite_eq', mem_range]
  split_ifs with h1 h2 h3
  · rfl
  · omega
  · rw [h (show n < j+1 by omega), zero_mul]
  · rw [h (show n < j+1 by omega), h (show n < j by omega), zero_mul, zero_mul]

def localEquation (K : Kernel) : Prop :=
  ∀ n j, (R.x n - R.x j) * K n j =
    R.x n * K (n-1) j - R.x (j+1) * K n (j+1)

theorem commutes_iff {K : Kernel} (h : Lower K) :
    Commutes R.gen K ↔ R.localEquation K := by
  constructor
  · intro hc n j
    have e := hc.at_entry n j
    rw [left, R.right h] at e
    linarith only [e]
  · intro hc
    funext n j
    rw [left, R.right h]
    linarith only [hc n j]

end Rates
end DeathKernels
