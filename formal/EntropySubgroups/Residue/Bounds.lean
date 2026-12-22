import EntropySubgroups.Residue.Rows

/-!
# Uniform bounds and the large-scale entropy limit

Counting the integer points between zero and the scale gives a lower
bound for the partition function. The peak bound then gives the entropy
lower bound, and for fixed modulus it approaches the entropy upper bound.
-/

noncomputable section

open Finset Filter Real
open scoped Topology
open EntropyIncrements.Gauss

namespace EntropySubgroups.Residue

open Theta

variable {s : ℝ}

/-- At least `s` integers in the interval [0,s] contribute at least 1/2 each. -/
theorem half_scale_le_partition (hs : 0 < s) : s / 2 ≤ partition s := by
  let u := range (⌊s⌋₊ + 1)
  have ha (n : ℕ) (hn : n ∈ u) : (1:ℝ) / 2 ≤ kernel s n := by
    have hl : (n : ℝ) ≤ s :=
      (Nat.cast_le.mpr (Nat.le_of_lt_succ (mem_range.mp hn))).trans (Nat.floor_le hs.le)
    have hsq := pow_le_pow_left₀ (Nat.cast_nonneg _) hl 2
    unfold kernel
    rw [Int.cast_natCast]
    refine le_trans ?_ (Real.add_one_le_exp _)
    rw [← sub_le_iff_le_add, le_div_iff₀ (by positivity)]
    linarith only [hsq]
  have ht := (kernel_summable hs).sum_le_tsum (u.image (fun n : ℕ => (n : ℤ)))
    (fun z _ => (kernel_pos s z).le)
  rw [sum_image Nat.cast_injective.injOn] at ht
  refine le_trans ?_ ((sum_le_sum ha).trans ht)
  rw [sum_const, nsmul_eq_mul, show u.card = ⌊s⌋₊ + 1 from card_range _]
  push_cast
  linarith only [Nat.lt_floor_add_one s]

variable (p : ℕ) [NeZero p]

theorem mass_upper (hs : 0 < s) (a : ZMod p) :
    mass p s a ≤ 1 / (p : ℝ) + 4 / s := by
  refine (mass_upper_partition p hs a).trans (add_le_add le_rfl ?_)
  rw [div_le_div_iff₀ (partition_pos hs) hs]
  linarith only [half_scale_le_partition hs]

/-- A peak bound controls Shannon entropy from below. -/
theorem h_of_cap (hs : 0 < s) {u : ℝ} (hu : ∀ a, mass p s a ≤ u) :
    -log u ≤ h p s := by
  calc
    _ = ∑ a, mass p s a * (-log u) := by
        rw [← sum_mul, (mass_isLaw p hs).2, one_mul]
    _ ≤ _ := sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
      (neg_le_neg (log_le_log (mass_pos p hs a) (hu a))) (mass_pos p hs a).le

theorem h_lower (hs : 0 < s) : log (min s (p : ℝ)) - log 5 ≤ h p s := by
  have hp : 0 < (p : ℝ) := Nat.cast_pos.mpr (NeZero.pos p)
  have hm := lt_min hs hp
  have hu (a : ZMod p) : mass p s a ≤ 5 / min s (p : ℝ) := by
    refine (mass_upper p hs a).trans ?_
    have h₁ := one_div_le_one_div_of_le hm (min_le_right s (p : ℝ))
    have h₂ := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 4) hm (min_le_left s (p : ℝ))
    exact (add_le_add h₁ h₂).trans_eq (by ring)
  simpa only [log_div (by norm_num : (5:ℝ) ≠ 0) hm.ne', neg_sub] using h_of_cap p hs hu

theorem h_upper (hs : 0 < s) : h p s ≤ log p := by
  have hp : 0 < (p : ℝ) := Nat.cast_pos.mpr (NeZero.pos p)
  have ht (a : ZMod p) (_ : a ∈ univ) :
      mass p s a * (-log (mass p s a)) ≤
        mass p s a * log p + ((p : ℝ)⁻¹ - mass p s a) := by
    have ha := mass_pos p hs a
    have hq := log_le_sub_one_of_pos (div_pos (inv_pos.mpr hp) ha)
    rw [log_div (inv_pos.mpr hp).ne' ha.ne', log_inv] at hq
    have hm := mul_le_mul_of_nonneg_left hq ha.le
    rw [mul_sub _ (_ / _) 1, mul_div_cancel₀ _ ha.ne'] at hm
    linarith only [hm]
  refine (sum_le_sum ht).trans_eq ?_
  rw [sum_add_distrib, ← sum_mul, sum_sub_distrib, sum_const,
    card_univ, ZMod.card, nsmul_eq_mul, mul_inv_cancel₀ hp.ne', (mass_isLaw p hs).2]
  ring

theorem h_top : Tendsto (h p) atTop (𝓝 (log p)) := by
  have hp : 0 < (p : ℝ) := Nat.cast_pos.mpr (NeZero.pos p)
  have hm : Tendsto (fun s : ℝ => 1 / (p : ℝ) + 4 / s) atTop (𝓝 (1 / (p : ℝ))) := by
    have hdiv := (tendsto_id : Tendsto (fun s : ℝ => s) atTop atTop).const_div_atTop (4 : ℝ)
    simpa only [add_zero] using hdiv.const_add (1 / (p : ℝ))
  have hl := (hm.log (by positivity)).neg
  rw [show -log (1 / (p : ℝ)) = log p by rw [one_div, log_inv, neg_neg]] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
    exact h_of_cap p hs (mass_upper p hs)
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
    exact h_upper p hs

end EntropySubgroups.Residue
