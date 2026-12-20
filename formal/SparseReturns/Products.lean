import SparseReturns.Valuation
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Logarithmic size accounting on the original prime set -/

open Finset Real

namespace SparseReturns
noncomputable section

variable {d m p : ℕ}

def assemble (d : ℕ) (w : ℕ → ℕ) : ℕ :=
  ∏ p ∈ d.primeFactors, p ^ w p

theorem assemble_pos (d : ℕ) (w : ℕ → ℕ) : 0 < assemble d w :=
  Finset.prod_pos (fun _ hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _)

theorem assembled_factor (w : ℕ → ℕ) (hp : p ∈ d.primeFactors) :
    (assemble d w).factorization p = w p := by
  unfold assemble
  rw [Nat.factorization_prod_apply
    (fun q hq => pow_ne_zero _ (Nat.prime_of_mem_primeFactors hq).ne_zero)]
  rw [Finset.sum_eq_single_of_mem p hp,
    (Nat.prime_of_mem_primeFactors hp).factorization_pow, Finsupp.single_eq_same]
  intro q hq hqp
  rw [(Nat.prime_of_mem_primeFactors hq).factorization_pow,
    Finsupp.single_eq_of_ne hqp.symm]

theorem log_assembled (d : ℕ) (w : ℕ → ℕ) :
    log (assemble d w) = ∑ p ∈ d.primeFactors, (w p : ℝ)*log p := by
  unfold assemble
  rw [Nat.cast_prod, Real.log_prod]
  · simp only [Nat.cast_pow, Real.log_pow]
  · intro p hp
    exact Nat.cast_ne_zero.mpr (pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero)

theorem log_prime_sum (hd : 0 < d) (hm : 0 < m) (h : m ∣ d) :
    (∑ p ∈ d.primeFactors, (m.factorization p : ℝ)*log p) = log m := by
  have he : assemble d (fun p => m.factorization p) = m := by
    unfold assemble
    refine Eq.trans (Finset.prod_subset (Nat.primeFactors_mono h hd.ne') ?_).symm
      (Nat.prod_factorization_pow_eq_self hm.ne')
    intro p _ hp
    rw [← Nat.support_factorization, Finsupp.notMem_support_iff] at hp
    simp [hp]
  rw [← log_assembled d (fun p => m.factorization p), he]

end
end SparseReturns
