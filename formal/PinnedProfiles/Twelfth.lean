import PinnedProfiles.RankedEnergy
import PinnedProfiles.PriceBound
import PinnedProfiles.Slow

/-! Convert a subpolynomial budget into decay at exp(−n^(2/3)). -/

noncomputable section
open Finset SpreadProjections
open scoped Classical

namespace PinnedProfiles


open Real

def scale (n : ℕ) := (n:ℝ) ^ (1/12:ℝ)

theorem scale_power (n : ℕ) : (scale n)^12 = (n:ℝ) := by
  rw [scale, ← rpow_mul_natCast (Nat.cast_nonneg _)]
  norm_num

theorem scale_eight (n : ℕ) : (scale n)^8 = (n:ℝ) ^ (2/3:ℝ) := by
  rw [scale, ← rpow_mul_natCast (Nat.cast_nonneg _)]
  norm_num

theorem scale_mono {N n : ℕ} (h : N ≤ n) : scale N ≤ scale n :=
  rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast h) (by norm_num)

theorem scale_large (M : ℝ) :
    ∀ᶠ l : ℕ in Filter.atTop, M ≤ scale (2^l) := by
  have h := (tendsto_rpow_atTop (show (0:ℝ) < 1/12 by norm_num)).comp
    (tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 2 by norm_num))
  filter_upwards [h.eventually (Filter.eventually_ge_atTop M)] with l hl
  simpa [scale] using hl

theorem scale_absorb {n : ℕ} {ζ C : ℝ} (h₀ : 1 ≤ scale n) (hz : 0 < ζ)
    (hc : C ≤ ζ * scale n) : C * scale n ≤ ζ * n := by
  have hh := pow_le_pow_right₀ h₀ (show 2 ≤ (12:ℕ) by decide)
  rw [scale_power] at hh
  exact (mul_le_mul_of_nonneg_right hc (zero_le_one.trans h₀)).trans
    (by rw [mul_assoc, ← sq]; exact mul_le_mul_of_nonneg_left hh hz.le)

theorem stretch_left {n : ℕ} {ζ B : ℝ} (hB : 0 < B) (hz : 0 < ζ)
    (h₀ : 1 ≤ scale n) (h₁ : log (2/ζ) ≤ scale n) (h₂ : log B ≤ scale n)
    (h₃ : 3 ≤ log 2 * ζ * scale n) :
    log (2*B/ζ) + (n:ℝ) ^ (2/3:ℝ) ≤ log 2 * ζ * n := by
  have hp := zero_le_one.trans h₀
  have hs : scale n ≤ scale n ^ 8 := by simpa using
    (pow_le_pow_right₀ h₀ (show 1 ≤ (8:ℕ) by decide))
  have ht := pow_le_pow_right₀ h₀ (show 9 ≤ (12:ℕ) by decide)
  rw [scale_power] at ht
  rw [show 2*B/ζ = 2/ζ*B by ring,log_mul (by positivity) hB.ne',← scale_eight]
  have hq := mul_le_mul_of_nonneg_right h₃ (pow_nonneg hp 8)
  have hh := mul_le_mul_of_nonneg_left ht (show 0 ≤ log 2 * ζ from
    mul_nonneg (log_nonneg (by norm_num)) hz.le)
  linarith only [h₁,h₂,hs,hq,hh]

theorem stretch_right {n b J : ℕ} {ζ B K : ℝ} (hz : 0 < ζ) (h₀ : 1 ≤ scale n)
    (h₁ : log B ≤ scale n) (h₂ : 0 ≤ K) (h₃ : K ≤ scale n)
    (hb : 0 < (b:ℝ)) (hb' : (b:ℝ) ≤ scale n)
    (ht : (n:ℝ) ≤ (3/2)*J*b) (h₄ : 1 ≤ ζ * scale n) :
    (log B + (n:ℝ) ^ (2/3:ℝ)) * K ≤ 3*ζ*J := by
  have hp := zero_le_one.trans h₀
  have hs : scale n ≤ scale n ^ 8 := by simpa using
    (pow_le_pow_right₀ h₀ (show 1 ≤ (8:ℕ) by decide))
  have hq : (log B + (n:ℝ) ^ (2/3:ℝ)) * K ≤ 2*scale n^8*scale n := by
    rw [← scale_eight]
    exact mul_le_mul (by linarith) h₃ h₂ (by positivity)
  apply le_of_mul_le_mul_right _ hb
  have ht' := pow_le_pow_right₀ h₀ (show 11 ≤ (12:ℕ) by decide)
  rw [scale_power] at ht'
  apply (mul_le_mul hq hb' hb.le (by positivity)).trans
  linarith only [mul_le_mul_of_nonneg_right h₄ (pow_nonneg hp 10),
    mul_le_mul_of_nonneg_left ht' hz.le, mul_le_mul_of_nonneg_left ht hz.le]

end PinnedProfiles
