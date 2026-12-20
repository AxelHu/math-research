import AtomicProfiles.WordSum
import AtomicProfiles.Profile
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Summed squared error from the constant one. -/

noncomputable section
namespace AtomicProfiles
open Finset SpectralThresholds Real

variable {b n k : ℕ} {s : Finset ℕ}

def wordConstant (b : ℕ) := 4 * Real.pi^2 / ((b:ℝ)-1)^2

lemma wordConstant_pos (hb : 2 ≤ b) : 0 < wordConstant b := by
  have hb' : (1:ℝ) < b := by exact_mod_cast (show 1 < b from hb)
  exact div_pos (by positivity) (pow_pos (sub_pos.mpr hb') _)

lemma wordNumber_upper (hb : 2 ≤ b) (hn : 0 < n) (hs : s ⊆ range n) :
    wordNumber b n s ≤ 1 / ((b:ℝ)-1) := by
  have hb' : (1:ℝ) < b := by exact_mod_cast (show 1 < b from hb)
  have ht : numeral b s ≤ numeral b (range n) :=
    sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => Nat.zero_le _)
  have hc : numeral b s * (b-1) ≤ b^n-1 := by
    have := Nat.mul_le_mul_right (b-1) ht
    have := numeral_full hb n
    omega
  rw [wordNumber, div_le_div_iff₀ (denominator_pos hb hn) (sub_pos.mpr hb'), one_mul,
    ← Nat.cast_one (R := ℝ), ← Nat.cast_sub (show 1 ≤ b by omega)]
  exact_mod_cast hc

lemma word_chord (hb : 2 ≤ b) (hn : 0 < n) (hs : s ⊆ range n) :
    ‖first (wordPoint b n s) - 1‖^2 ≤
      (2*Real.pi)^2 / ((b:ℝ)-1) * wordNumber b n s := by
  have hx : 0 ≤ wordNumber b n s := by unfold wordNumber; positivity
  have hl : ‖first (wordPoint b n s) - 1‖ ≤ 2*Real.pi * wordNumber b n s := by
    rw [first, wordPoint, AddCircle.toCircle_apply_mk, div_one, Circle.coe_exp,
      mul_comm _ Complex.I]
    exact Real.norm_exp_I_mul_ofReal_sub_one_le.trans (by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)])
  apply (pow_le_pow_left₀ (norm_nonneg _) hl 2).trans
  rw [mul_pow, sq (wordNumber b n s), div_eq_mul_one_div, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (wordNumber_upper hb hn hs) hx) (sq_nonneg _)

theorem word_energy_sum (hb : 2 ≤ b) (hn : 0 < n) (hk : 0 < k) :
    (∑ s ∈ (range n).powersetCard k, ‖first (wordPoint b n s) - 1‖^2) ≤
    (n.choose k:ℝ) * (wordConstant b * k / n) := by
  have hb' : (1:ℝ) < b := by exact_mod_cast (show 1 < b from hb)
  apply (sum_le_sum (fun s hs => word_chord hb hn (mem_powersetCard.mp hs).1)).trans
  rw [← mul_sum, sum_wordNumber hb hn hk, wordConstant]
  apply le_of_eq
  field_simp
  ring

end AtomicProfiles
