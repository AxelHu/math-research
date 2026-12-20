import AtomicProfiles.Rates
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! A finite-horizon version of the weighted drop estimate. One may
truncate the allowed errors just after any chosen horizon. -/

noncomputable section
namespace AtomicProfiles
open Finset

def allowance (m i : ℕ) := rate m i * (m*2^i:ℕ)

lemma allowance_nonneg (m i : ℕ) : 0 ≤ allowance m i :=
  mul_nonneg (rate_nonneg m i) (Nat.cast_nonneg _)

lemma allowance_double (m i : ℕ) :
    2 * allowance m i ≤ allowance m (i+1) := by
  have hr : rate m i ≤ rate m (i+1) := by
    apply min_le_min le_rfl
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    rw [Nat.cast_add, Nat.cast_one]
    linarith
  rw [allowance, allowance, pow_succ, ← Nat.mul_assoc, Nat.cast_mul _ (2:ℕ),
    Nat.cast_ofNat, mul_comm (2:ℝ), mul_assoc]
  exact mul_le_mul_of_nonneg_right hr (by positivity)

def truncateErrors (z : ℕ → ℝ) (H i : ℕ) := if i < H then z i else 0

lemma truncate_mono {z : ℕ → ℝ} (hz : ∀ i, 0 ≤ z i) (ha : Antitone z) (H : ℕ) :
    Antitone (truncateErrors z H) := by
  intro i j h
  unfold truncateErrors
  split_ifs
  · exact ha h
  · omega
  · exact hz i
  · exact le_rfl

lemma weighted_drop {w z : ℕ → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hg : ∀ i, 2 * w i ≤ w (i+1)) (hz : ∀ i, 0 ≤ z i) (N : ℕ) (he : z N = 0) :
    ∑ i ∈ range N, w i * z i ≤ 2 * ∑ i ∈ range N, w i * (z i - z (i+1)) := by
  have hshift : 2 * ∑ i ∈ range N, w i * z (i+1) ≤ ∑ i ∈ range N, w i * z i := by
    rw [mul_sum]
    apply le_trans (b := ∑ i ∈ range N, w (i+1) * z (i+1))
    · apply sum_le_sum
      intro i _
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hg i) (hz _)
    · have ht := sum_range_succ' (fun i => w i * z i) N
      rw [sum_range_succ, he, mul_zero, add_zero] at ht
      exact le_trans (le_add_of_nonneg_right (mul_nonneg (hw 0) (hz 0))) ht.ge
  simp_rw [mul_sub, sum_sub_distrib]
  linarith

end AtomicProfiles
