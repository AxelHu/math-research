import DependentOverlaps.Reveal.Whole
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
The bit-valued statement with the exact constants of the random-reveal
lemma. Both the number of slots and the alphabet are arbitrary and finite.
-/

noncomputable section
namespace DependentOverlaps.Reveal
open Finset

def bits (x : ℝ) := Real.log x / Real.log 2

def bitRate (δ γ : ℝ) := -bits (1-δ+δ*(2 : ℝ)^(-γ))

theorem bits_mul (x : ℝ) : bits x * Real.log 2 = Real.log x :=
  div_mul_cancel₀ _ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'

theorem bitRate_mul (δ γ : ℝ) : bitRate δ γ * Real.log 2 = rate δ ((2 : ℝ)^(-γ)) := by
  rw [bitRate, neg_mul, bits_mul, rate]

theorem bitRate_pos {δ γ : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1) (hg : 0 < γ) :
    0 < bitRate δ γ := by
  have hl := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  apply pos_of_mul_pos_left _ hl.le
  rw [bitRate_mul]
  exact rate_pos hd hd' (Real.rpow_pos_of_pos (by norm_num) _)
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr hg))

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [Nonempty α] [DecidableEq α]

theorem random_reveal_bits {p : (ι → α) → ℝ} {e : Finset (ι → α)} {q : α → ℝ}
    {δ γ : ℝ} {L : ℕ} (hp : ∀ x, 0 ≤ p x) (h1 : ∑ x, p x = 1)
    (hq₀ : ∀ b, 0 ≤ q b) (hq : ∑ b, q b = 1) (hd : 0 < δ) (hd' : δ ≤ 1) (hg : 0 < γ)
    (hminor : ∀ i x, 0 < mass p univ {i} x → ∀ b,
      δ * q b ≤ slice p univ {i} x i b / mass p univ {i} x)
    (hs : ∀ t x, (∑ y ∈ fiber e t x, ∏ i ∈ t, q (y i)) ≤ (2 : ℝ)^(-γ * t.card))
    (hL : 2 * bits (Fintype.card α) + bitRate δ γ ≤ (L : ℝ) * bitRate δ γ) :
    (∑ x ∈ e, p x) ≤ (2 : ℝ)^(-(bitRate δ γ * Fintype.card ι / (2 : ℝ)^(L+1))) := by
  have hl := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hL' := mul_le_mul_of_nonneg_right hL hl.le
  rw [add_mul, mul_assoc, bits_mul, bitRate_mul, mul_assoc, bitRate_mul] at hL'
  have hr := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (-γ)
  have hr' := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2) (neg_lt_zero.mpr hg)
  have hs' (t) (x) :
      (∑ y ∈ fiber e t x, ∏ i ∈ t, q (y i)) ≤ ((2 : ℝ)^(-γ)) ^ t.card := by
    rw [← Real.rpow_mul_natCast (by norm_num)]
    exact hs t x
  refine (random_reveal_table hp h1 hq₀ hq hd hd' hr hr' hminor hs' hL').trans_eq ?_
  rw [← bitRate_mul, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  congr 1
  ring

end DependentOverlaps.Reveal
