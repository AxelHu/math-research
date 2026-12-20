import SpectralThresholds.Messages
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! A uniform thinning rule that preserves divergence and bounds every partial sum. -/

noncomputable section
namespace SpectralThresholds
open Finset Real Filter
open scoped Topology

def reservoir (q : ℕ → ℝ) (n : ℕ) := 1 + ∑ i ∈ range n, q i

def thin (q : ℕ → ℝ) (n : ℕ) := q n / reservoir q (n+1)

variable {q : ℕ → ℝ} (hq : ∀ i, 0 ≤ q i)

lemma reservoir_succ (q : ℕ → ℝ) (n : ℕ) :
    reservoir q (n+1) = reservoir q n + q n := by
  simp [reservoir, sum_range_succ, add_assoc]

include hq

lemma reservoir_one (n : ℕ) : 1 ≤ reservoir q n :=
  le_add_of_nonneg_right (sum_nonneg (fun i _ => hq i))

lemma reservoir_pos (n : ℕ) : 0 < reservoir q n :=
  lt_of_lt_of_le zero_lt_one (reservoir_one hq n)

lemma thin_nonneg (n : ℕ) : 0 ≤ thin q n := div_nonneg (hq n) (reservoir_pos hq _).le

lemma thin_log (n : ℕ) :
    thin q n ≤ log (reservoir q (n+1)) - log (reservoir q n) := by
  have h := reservoir_pos hq n
  have g := reservoir_pos hq (n+1)
  have hh := log_le_sub_one_of_pos (div_pos h g)
  rw [log_div h.ne' g.ne', div_sub_one g.ne', reservoir_succ, sub_add_cancel_left,
    neg_div, ← reservoir_succ] at hh
  unfold thin
  linarith only [hh]

theorem thin_prefix (n : ℕ) :
    ∑ i ∈ range n, thin q i ≤ log (reservoir q n) := by
  have h := sum_le_sum (s := range n) (fun i _ => thin_log hq i)
  rw [sum_range_sub (fun i => log (reservoir q i))] at h
  simpa [reservoir] using h

lemma log_thin (n : ℕ) (ht : thin q n ≤ 1/2) :
    log (reservoir q (n+1)) - log (reservoir q n) ≤ 2 * thin q n := by
  have h := reservoir_pos hq n
  have g := reservoir_pos hq (n+1)
  have hh := log_le_sub_one_of_pos (div_pos g h)
  rw [log_div g.ne' h.ne', div_sub_one h.ne'] at hh
  apply hh.trans
  unfold thin at ht ⊢
  rw [← mul_div_assoc, div_le_div_iff₀ h g, reservoir_succ, add_sub_cancel_left]
  have he := (div_le_iff₀ g).mp ht
  rw [reservoir_succ] at he
  nlinarith only [mul_le_mul_of_nonneg_left he (hq n)]

end SpectralThresholds
