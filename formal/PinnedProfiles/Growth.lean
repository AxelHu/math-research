import PinnedProfiles.Profile

/-! Convert the schedule factor, the profile product and free choices to dimension exponents. -/

noncomputable section
open Finset SpreadProjections
open scoped Classical

namespace PinnedProfiles


open Real

theorem early_scale {J : ℕ} {L R : ℝ} (hr : 1 ≤ R) (hl : 1 < L)
    (hj : J = ⌊log R / log L⌋₊) : L ^ J ≤ R := by
  have hp := zero_lt_one.trans_le hr
  have hq := zero_lt_one.trans hl
  rw [← log_le_log_iff (pow_pos hq _) hp, log_pow, ← le_div_iff₀ (log_pos hl), hj]
  exact Nat.floor_le (div_nonneg (log_nonneg hr) (log_pos hl).le)

theorem late_scale {J : ℕ} {L R : ℝ} (hr : 1 ≤ R) (hl : 1 < L)
    (hj : J = ⌊log R / log L⌋₊) : R < L ^ (J+1) := by
  have hp := zero_lt_one.trans_le hr
  have hq := zero_lt_one.trans hl
  rw [← log_lt_log_iff hp (pow_pos hq _), log_pow, ← div_lt_iff₀ (log_pos hl), hj]
  push_cast
  exact Nat.lt_floor_add_one _

theorem light_power {J : ℕ} {L R η γ : ℝ} (hr : 1 ≤ R) (hl : 1 < L)
    (hj : J = ⌊log R / log L⌋₊) (hγ : 2 ≤ L ^ γ) (he : γ ≤ η) :
    (2:ℝ)^J * (1/L) ^ (η * J) ≤ L ^ (η-γ) * R ^ (-(η-γ)) := by
  have hp := zero_lt_one.trans hl
  have hR := zero_lt_one.trans_le hr
  have hh := Real.rpow_le_rpow_of_nonpos hR (late_scale hr hl hj).le
    (neg_nonpos.mpr (sub_nonneg.mpr he))
  calc
    _ ≤ (L ^ γ)^J * (1/L) ^ (η * J) := by gcongr
    _ = L ^ (η-γ) * (L ^ (J+1)) ^ (-(η-γ)) := by
      rw [← rpow_mul_natCast hp.le, one_div, inv_rpow hp.le, ← rpow_neg hp.le,
        ← rpow_add hp, ← rpow_natCast_mul hp.le, ← rpow_add hp]
      congr 1
      push_cast
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hh (by positivity)

def costExponent (h d η γ : ℝ) := γ + h + d*η

theorem count_power {J : ℕ} {L R h d η γ : ℝ} (hr : 1 ≤ R) (hl : 1 < L)
    (hj : J = ⌊log R / log L⌋₊) (hγ : 2 ≤ L ^ γ)
    (he : 0 ≤ costExponent h d η γ) :
    (2:ℝ)^J * L ^ (h * J) * (L ^ d) ^ (η * J) ≤ R ^ costExponent h d η γ := by
  have hp := zero_lt_one.trans hl
  calc
    _ ≤ (L ^ γ)^J * L ^ (h * J) * (L ^ d) ^ (η * J) := by gcongr
    _ = (L^J) ^ costExponent h d η γ := by
      rw [← rpow_mul_natCast hp.le, ← rpow_mul hp.le, ← rpow_add hp, ← rpow_add hp,
        ← rpow_natCast_mul hp.le]
      unfold costExponent
      congr 1
      ring
    _ ≤ _ := rpow_le_rpow (pow_nonneg hp.le _) (early_scale hr hl hj) he

theorem compression_power {J : ℕ} {L R h d η γ s C : ℝ} (hr : 1 ≤ R) (hl : 1 < L)
    (hj : J = ⌊log R / log L⌋₊) (hγ : 2 ≤ L ^ γ) (he : 0 ≤ costExponent h d η γ)
    (hc : 0 ≤ C) :
    C * R ^ (-s) * 2^J * L ^ (h * J) * (L ^ d) ^ (η * J) ≤
      C * R ^ (-(s - costExponent h d η γ)) := by
  have hp := zero_lt_one.trans_le hr
  have hh := count_power (h:=h) (d:=d) (η:=η) hr hl hj hγ he
  have hw := mul_le_mul_of_nonneg_left hh (show 0 ≤ C * R ^ (-s) by positivity)
  rw [show -(s - costExponent h d η γ) = -s + costExponent h d η γ by ring,rpow_add hp]
  simpa only [mul_assoc] using hw

end PinnedProfiles
