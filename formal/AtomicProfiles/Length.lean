import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Information in a word of a prescribed Hamming weight. -/

noncomputable section
namespace AtomicProfiles
open Finset Real

def bits (n k : ℕ) := (k : ℝ) * (1 + log (n / (k:ℝ)))

@[simp] lemma bits_zero (n : ℕ) : bits n 0 = 0 := by simp [bits]

lemma bits_full (n : ℕ) (hn : 0 < n) : bits n n = n := by
  simp [bits, div_self (show (n : ℝ) ≠ 0 by positivity)]

lemma bits_at_least {n k : ℕ} (hk : k ≤ n) : (k:ℝ) ≤ bits n k := by
  rcases Nat.eq_zero_or_pos k with rfl|h
  · simp
  have hq : 1 ≤ (n : ℝ)/k := (one_le_div (by positivity)).mpr (by exact_mod_cast hk)
  exact le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (log_nonneg hq))

lemma bits_le {n k : ℕ} (hk : k ≤ n) : bits n k ≤ n := by
  rcases Nat.eq_zero_or_pos k with rfl|h
  · simp
  have hn : 0 < n := h.trans_le hk
  have hh := log_le_sub_one_of_pos (show 0 < (n:ℝ)/k by positivity)
  calc
    _ ≤ (k:ℝ) * (n/k : ℝ) := mul_le_mul_of_nonneg_left (by linarith only [hh]) (by positivity)
    _ = n := mul_div_cancel₀ _ (by positivity)

lemma bits_positive {n k : ℕ} (hk : 0 < k) (h : k ≤ n) :
    1 + log (n:ℝ) ≤ bits n k := by
  have hn : 0 < n := hk.trans_le h
  have hq : 1 ≤ (n : ℝ)/k := (one_le_div (by positivity)).mpr (by exact_mod_cast h)
  have hk1 : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have ht := le_mul_of_one_le_left (log_nonneg hq) hk1
  rw [log_div (by positivity) (by positivity)] at ht
  rw [bits, log_div (by positivity) (by positivity)]
  linarith only [ht, log_le_sub_one_of_pos (show 0 < (k:ℝ) by positivity)]

lemma bits_mono {n N k : ℕ} (hk : 0 < k) (h : 0 < n) (hn : n ≤ N) :
    bits n k ≤ bits N k := by
  unfold bits
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (log_le_log (by positivity)
    (div_le_div_of_nonneg_right (by exact_mod_cast hn) (by positivity)))) (by positivity)

end AtomicProfiles
