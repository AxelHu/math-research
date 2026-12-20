import AnalyticOverlaps.FieldZeroList
import Mathlib.Topology.Order.IntermediateValue

/-!
# Dyadic observation heights

For a positive observation s we use the least integer m such that
2^(-m) < s. In particular the convention at equality is fixed.
-/

noncomputable section
namespace AnalyticOverlaps.Field
open Set Metric Filter Topology

lemma exists_half_power {s : ℝ} (h : 0 < s) : ∃ m : ℕ, (1 / 2 : ℝ) ^ m < s :=
  ((tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ (1 / 2 : ℝ) by norm_num)
    (by norm_num)).eventually (gt_mem_nhds h)).exists

def height (s : ℝ) : ℕ := if h : 0 < s then Nat.find (exists_half_power h) else 0

lemma height_lower {s : ℝ} (hs : 0 < s) : (1 / 2 : ℝ) ^ height s < s := by
  rw [height, dif_pos hs]
  exact Nat.find_spec (exists_half_power hs)

lemma height_upper {s : ℝ} (hs : 0 < s) {i : ℕ} (hi : i < height s) :
    s ≤ (1 / 2 : ℝ) ^ i := by
  rw [height, dif_pos hs] at hi
  exact le_of_not_gt (Nat.find_min (exists_half_power hs) hi)

theorem height_tendsto {s : ℕ → ℝ}
    (ht : Tendsto s atTop (𝓝 0)) (hp : ∀ᶠ j : ℕ in atTop, 0 < s j) :
    Tendsto (fun j => height (s j)) atTop atTop := by
  refine tendsto_atTop.2 fun i => ?_
  filter_upwards [hp, ht.eventually (gt_mem_nhds (show 0 < (1 / 2 : ℝ) ^ i by positivity))]
    with j hj h
  by_contra! hsmall
  have hb := pow_le_pow_of_le_one (show 0 ≤ (1 / 2 : ℝ) by norm_num)
    (by norm_num) hsmall.le
  exact not_lt.mpr hb ((height_lower hj).trans h)

theorem half_root {c : ℕ} (hc : 0 < c) :
    ∃ b : ℝ, 0 < b ∧ b < 1 ∧ b ^ (2 * c) = 1 / 2 := by
  have hn : 2 * c ≠ 0 := by omega
  have hm : (1 / 2 : ℝ) ∈ Icc ((0 : ℝ) ^ (2 * c)) (1 ^ (2 * c)) := by
    rw [zero_pow hn, one_pow]
    constructor <;> norm_num
  obtain ⟨b, hb, he⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ 1 by norm_num)
    (continuousOn_id.pow (2 * c)) hm
  change b ^ (2 * c) = 1 / 2 at he
  have h₀ : b ≠ 0 := by
    intro h
    rw [h, zero_pow hn] at he
    norm_num at he
  have h₁ : b ≠ 1 := by
    intro h
    rw [h, one_pow] at he
    norm_num at he
  exact ⟨b, lt_of_le_of_ne hb.1 h₀.symm, lt_of_le_of_ne hb.2 h₁, he⟩

theorem height_decay {b s : ℝ} {c : ℕ} (hb : 0 ≤ b) (hb' : b ≤ 1)
    (he : b ^ (2 * c) = 1 / 2) (hs : 0 < s) (hm : 2 ≤ height s) :
    s ≤ b ^ (c * height s) := by
  apply (height_upper hs (show height s - 1 < height s by omega)).trans
  rw [← he, ← pow_mul]
  apply pow_le_pow_of_le_one hb hb'
  rw [mul_comm 2 c, mul_assoc]
  exact Nat.mul_le_mul_left c (by omega)

end AnalyticOverlaps.Field
