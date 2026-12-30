module
public import PriceImaginary.Sector
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The sign survives all powers of the explicit moment
-/

@[expose] public section

namespace PhasePrices.Imaginary

open Complex
open scoped ComplexConjugate

/-- The unnormalized oriented moment, where N is the size of the word
space. Its value for the unphased table is p N. -/
noncomputable def raw (p N k : ℕ) : ℂ :=
  p * (N : ℂ) + ((p : ℂ) - 1) * p *
    (I ^ (-(k : ℤ)) - 1 + k * (I - 1))

private theorem quarter_turn (k : ℕ) :
    ∃ a b : ℚ, (I ^ (-(k : ℤ))).re = a ∧ (I ^ (-(k : ℤ))).im = b ∧
      -1 ≤ a ∧ a ≤ 1 ∧ -1 ≤ b ∧ b ≤ 1 := by
  induction k with
  | zero => exact ⟨1, 0, by norm_num⟩
  | succ k ih =>
    obtain ⟨a, b, ha, hb, ha₀, ha₁, hb₀, hb₁⟩ := ih
    have he : I ^ (-((k+1 : ℕ) : ℤ)) = I ^ (-(k : ℤ)) * (-I) := by
      rw [Nat.cast_add, Nat.cast_one, neg_add, zpow_add₀ I_ne_zero, zpow_neg_one, inv_I]
    refine ⟨b, -a, ?_, ?_, hb₀, hb₁, by linarith, by linarith⟩
    · rw [he, mul_neg, neg_re, mul_I_re, neg_neg, hb]
    · rw [he, mul_neg, neg_im, mul_I_im, ha, Rat.cast_neg]

/-- Rational coordinates in the open sector between 1 and 1+i. -/
theorem raw_sector {p N k : ℕ} (hp : 5 ≤ p) (hN : p ^ 3 ≤ N)
    (hk : 3 ≤ k) (hkp : 2*k ≤ p + 1) :
    ∃ a b : ℚ, (raw p N k).re = a ∧ (raw p N k).im = b ∧ 0 < b ∧ b < a := by
  obtain ⟨x, y, hx, hy, hx₀, _, hy₀, hy₁⟩ := quarter_turn k
  have hp' : (5 : ℚ) ≤ p := by exact_mod_cast hp
  have hk' : (3 : ℚ) ≤ k := by exact_mod_cast hk
  have hN' : (p : ℚ) ^ 3 ≤ N := by exact_mod_cast hN
  have hkp' : 2*(k : ℚ) ≤ p + 1 := by exact_mod_cast hkp
  refine ⟨p * (N : ℚ) + ((p : ℚ)-1)*p*(x-1-k),
    ((p : ℚ)-1)*p*(y+k), ?_, ?_, ?_, ?_⟩
  · unfold raw
    generalize I ^ (-(k : ℤ)) = w at hx ⊢
    simp [hx, sub_eq_add_neg]
  · unfold raw
    generalize I ^ (-(k : ℤ)) = w at hy ⊢
    simp [hy]
  · exact mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  · have h₁ : ((p : ℚ)-1)*(1+2*k+y-x) ≤ ((p : ℚ)-1)*(p+4) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h₂ : ((p : ℚ)-1)*(p+4) < N := by
      nlinarith [mul_nonneg (show 0 ≤ (p : ℚ) - 5 by linarith) (sq_nonneg (p : ℚ))]
    have h₃ := mul_lt_mul_of_pos_left (h₁.trans_lt h₂) (show (0 : ℚ) < p by linarith)
    linarith

theorem raw_all_powers {p N k : ℕ} (hp : 5 ≤ p) (hN : p ^ 3 ≤ N)
    (hk : 3 ≤ k) (hkp : 2*k ≤ p + 1) {n : ℕ} (hn : 0 < n) :
    raw p N k ^ n ≠ (conj (raw p N k)) ^ n := by
  obtain ⟨_, _, ha, hb, h₀, h₁⟩ := raw_sector hp hN hk hkp
  exact powers_ne ha hb h₀ h₁ hn

end PhasePrices.Imaginary
