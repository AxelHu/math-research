import AtomicProfiles.Rates

/-! The extra logarithm for the common Shannon tail. The kernel is
written with the reversed index i = j-h. -/

namespace AtomicProfiles
open Finset

def criticalKernel (j : ℕ) : ℕ :=
  ∑ i ∈ range j, min (2^(j-i)) (i+1)

lemma triangular_sum (n : ℕ) :
    2 * (∑ i ∈ range n, (i+1)) = n * (n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, mul_add, ih]
    ring

lemma early_kernel (j i : ℕ) (hi : i < (j+1)/2) :
    min (2^(j-i)) (i+1) = i+1 := by
  have hg (n : ℕ) : n+1 ≤ 2^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ]
      omega
  exact min_eq_right ((show i+1 ≤ j-i+1 by omega).trans (hg _))

theorem shannon_kernel (j : ℕ) :
    j^2 ≤ 8 * criticalKernel j ∧ 2 * criticalKernel j ≤ j * (j+1) := by
  let n := (j+1)/2
  have hlo : (∑ i ∈ range n, (i+1)) ≤ criticalKernel j := by
    have hs : range n ⊆ range j := range_mono (by dsimp [n]; omega)
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg
      (f := fun i => min (2^(j-i)) (i+1)) hs (fun _ _ _ => Nat.zero_le _))
    exact (sum_congr rfl (fun i hi => (early_kernel j i (mem_range.mp hi)).symm)).le
  constructor
  · calc
      j^2 ≤ (2*n)^2 := Nat.pow_le_pow_left (by dsimp [n]; omega) 2
      _ ≤ 4 * (n*(n+1)) := by nlinarith
      _ = 8 * (∑ i ∈ range n, (i+1)) := by rw [← triangular_sum]; ring
      _ ≤ _ := Nat.mul_le_mul_left 8 hlo
  · rw [← triangular_sum]
    exact Nat.mul_le_mul_left 2 (sum_le_sum (fun _ _ => min_le_right _ _))

end AtomicProfiles
