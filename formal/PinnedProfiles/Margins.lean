import PinnedProfiles.Band

/-! Three explicit error margins for the block n. The leaf exponent is s−1−δ. -/

noncomputable section
open Finset SpreadProjections
open scoped Classical

namespace PinnedProfiles


theorem two_neg (x : ℝ) : two (-x) = 1 / two x := by
  rw [one_div]
  exact Real.rpow_neg (by norm_num) _

theorem two_single : two 1 = 2 := by simp [two]

theorem noise_margin {d ζ q : ℝ} {J b n : ℕ}
    (h : (J:ℝ) + 1 + q + b*(d+1) ≤ 6*ζ*n) :
    noiseCost d (two (q-7*ζ*n)) b J ≤ two (-ζ*n) := by
  have hj : (J:ℝ) ≤ two J := by
    rw [two_nat]
    exact_mod_cast (Nat.lt_two_pow_self (n:=J)).le
  unfold noiseCost
  refine (mul_le_mul_of_nonneg_right hj
    (div_nonneg (two_pos _).le (half_pos (cutoff_pos _ _)).le)).trans ?_
  have h1 : two (q-7*ζ*n) / (cutoff d b / 2) =
      two (q-7*ζ*n) * two (d*b) * two b * two 1 := by
    rw [two_single, cutoff, div_div_eq_mul_div, div_eq_mul_inv _ (1 / _), one_div, inv_inv]
    ring
  rw [h1,← two_add,← two_add,← two_add,← two_add]
  exact two_mono (by linarith)

theorem light_margin {ζ : ℝ} {J b n : ℕ} (hz : 0 < ζ)
    (h : (J:ℝ) ≤ 3*ζ*n) (ht : (n:ℝ) ≤ (3/2)*J*b) :
    lightCost ζ b J ≤ two (-ζ*n) := by
  rw [lightCost, ← two_nat, ← two_neg, ← two_mul, ← two_add]
  exact two_mono (by linarith only [h,mul_le_mul_of_nonneg_left ht hz.le])

theorem count_margin {n D₀ c m J : ℕ} (W : Window n D₀ c m J)
    {d κ v e ζ s δ ℓ : ℝ} (hd : 0 ≤ d) (hz : 0 < ζ)
    (h : ℓ + J + rankLoss c m J d κ e ≤ (s+v-d-δ-18*d*ζ-ζ)*n) :
    countCost n c m J d κ v e ζ (two (ℓ - (s-1-δ)*n)) ≤ two (-ζ*n) := by
  rw [countCost, ← two_nat, ← two_mul, ← two_add,← two_add,← two_add,logProduct]
  apply two_mono
  have hw : (J:ℝ) * width c m ≤ n := by linarith [W.paying_time,Nat.cast_nonneg (α:=ℝ) D₀]
  linarith only [h,mul_le_mul_of_nonneg_left hw (show 0 ≤ d*ζ by positivity)]

structure Margins (n c m J : ℕ) (d κ v e ζ s δ ℓ q : ℝ) : Prop where
  noise : (J:ℝ) + 1 + q + width c m * (d+1) ≤ 6*ζ*n
  light : (J:ℝ) ≤ 3*ζ*n
  counting : ℓ + J + rankLoss c m J d κ e ≤ (s+v-d-δ-18*d*ζ-ζ)*n

end PinnedProfiles
