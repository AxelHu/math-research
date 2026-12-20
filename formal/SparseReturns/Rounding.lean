import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

/-! # Rounding each desired loss with the old valuation as a lower bound -/

open Real

namespace SparseReturns
noncomputable section

def boost (t : ℝ) (e c h : ℕ) : ℕ := ⌊t*e/h⌋₊ - c

variable {t : ℝ} {e c h : ℕ}

theorem boost_charge (ht : 0 ≤ t) (ht' : t ≤ 1) (hh : 0 < h) (e c : ℕ) :
    (h:ℝ)*boost t e c h ≤ e := by
  have he : (boost t e c h : ℝ) ≤ ⌊t*e/h⌋₊ := by
    exact_mod_cast Nat.sub_le ⌊t*e/h⌋₊ c
  have h₁ := he.trans (Nat.floor_le (show 0 ≤ t*e/h by positivity))
  have h₂ := (le_div_iff₀ (show 0 < (h:ℝ) by positivity)).mp h₁
  rw [mul_comm] at h₂
  exact h₂.trans (mul_le_of_le_one_left (by positivity) ht')

theorem boost_bracket (ht : 0 ≤ t) (hh : 0 < h) (hc : 1 ≤ c) (e : ℕ) :
    |((h*(c+boost t e c h) : ℕ):ℝ) - t*e| ≤ (h:ℝ)*c := by
  let q := ⌊t*e/h⌋₊
  have h₁ : (q:ℝ)*h ≤ t*e :=
    (le_div_iff₀ (by positivity)).mp (Nat.floor_le (by positivity))
  have h₂ : t*e < ((q:ℝ)+1)*h :=
    (div_lt_iff₀ (by positivity)).mp (Nat.lt_floor_add_one _)
  have h₃ : (q:ℝ) ≤ (c:ℝ)+boost t e c h := by
    exact_mod_cast (show q ≤ c + boost t e c h by unfold q boost; omega)
  have h₄ : (c:ℝ)+boost t e c h ≤ (q:ℝ)+c := by
    exact_mod_cast (show c + boost t e c h ≤ q+c by unfold q boost; omega)
  push_cast
  rw [abs_le]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right h₃ (Nat.cast_nonneg h),
      mul_le_mul_of_nonneg_left (show (1:ℝ) ≤ c by exact_mod_cast hc) (Nat.cast_nonneg h)]
  · nlinarith [mul_le_mul_of_nonneg_right h₄ (Nat.cast_nonneg h)]

theorem boost_error (ht : 0 ≤ t) (ht' : t ≤ 1) (hh : 0 < h) (hc : 1 ≤ c) (e : ℕ) :
    |((e-h*(c+boost t e c h) : ℕ):ℝ) - (1-t)*e| ≤ (h:ℝ)*c := by
  have h₁ := boost_bracket ht hh hc e
  rw [abs_le] at h₁ ⊢
  rcases le_total (h*(c+boost t e c h)) e with he|he
  · rw [Nat.cast_sub he]
    constructor <;> linarith
  · have hb : (e:ℝ) ≤ ((h*(c+boost t e c h) : ℕ):ℝ) := by exact_mod_cast he
    rw [Nat.sub_eq_zero_of_le he,Nat.cast_zero]
    constructor
    · linarith
    · have hp : 0 ≤ (1-t)*e := mul_nonneg (sub_nonneg.mpr ht') (Nat.cast_nonneg _)
      exact (sub_nonpos.mpr hp).trans (by positivity)

end
end SparseReturns
