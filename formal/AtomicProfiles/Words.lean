import AtomicProfiles.Length
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.FieldSimp

/-! The cardinality of binary words with exactly k ones. -/

noncomputable section
namespace AtomicProfiles
open Real

theorem choose_ratio {k n : ℕ} (h : k ≤ n) :
    ((n:ℝ)/k)^k ≤ n.choose k := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    cases n with
    | zero => exact (Nat.not_succ_le_zero _ h).elim
    | succ n =>
      have hkn := Nat.le_of_succ_le_succ h
      have hr : ((n.succ:ℝ)/k.succ)^k ≤ n.choose k := by
        rcases Nat.eq_zero_or_pos k with rfl|hp
        · simp
        have hq : (n.succ:ℝ)/k.succ ≤ n/k := by
          rw [div_le_div_iff₀ (by positivity) (by positivity),
            Nat.cast_succ, Nat.cast_succ]
          linarith only [show (k:ℝ) ≤ n by exact_mod_cast hkn]
        exact (pow_le_pow_left₀ (by positivity) hq k).trans (ih hkn)
      rw [pow_succ', div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      have he : (n.succ:ℝ) * (n.choose k:ℝ) =
          (n.succ.choose k.succ:ℝ) * (k.succ:ℝ) := by
        exact_mod_cast Nat.add_one_mul_choose_eq n k
      exact (mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg _)).trans he.le

lemma log_choose_lower {k n : ℕ} (hk : 0 < k) (h : k ≤ n) :
    k * log ((n:ℝ)/k) ≤ log (n.choose k) := by
  have hn : 0 < n := hk.trans_le h
  have hh := log_le_log (by positivity) (choose_ratio h)
  rwa [log_pow] at hh

lemma log_two_half : (1:ℝ)/2 ≤ log 2 := by
  have h := log_le_sub_one_of_pos (show (0:ℝ) < 2⁻¹ by norm_num)
  rw [log_inv] at h
  linarith only [h]

theorem word_information {k n : ℕ} (hk : 0 < k) (h : 2*k ≤ n) :
    bits n k ≤ 3 * log (n.choose k) := by
  have ht : 2 ≤ (n:ℝ)/k :=
    (le_div_iff₀ (by positivity)).mpr (by exact_mod_cast h)
  have h₂ := log_two_half.trans (log_le_log (by norm_num) ht)
  have hh := log_choose_lower hk (le_trans (by omega) h)
  unfold bits
  linarith only [hh, mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg k : (0:ℝ) ≤ k)]

end AtomicProfiles
