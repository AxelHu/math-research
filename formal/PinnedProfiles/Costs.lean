import PinnedProfiles.Duration

/-! Explicit cover loss and all three margins with a rank test at n/m² bad depths. -/

noncomputable section
open Finset SpreadProjections
open scoped Classical

namespace PinnedProfiles


namespace Block

variable {n D₀ c m J : ℕ} {ζ d κ P : ℝ}
  (U : Block n D₀ c m J ζ d κ P)

include U

theorem radial_loss (hz : 0 < ζ) :
    d*((n:ℝ)/m^2) ≤ ζ*n := by
  have h₁ : d ≤ ζ*m := (le_max_left _ _).trans ((le_max_right _ _).trans U.coarse)
  have h₂ : 1 ≤ (m:ℝ) := by exact_mod_cast U.window.positive
  have h₃ : (m:ℝ) ≤ (m:ℝ)^2 := by nlinarith
  rw [← mul_div_assoc, div_le_iff₀ (pow_pos (zero_lt_one.trans_le h₂) 2)]
  linarith only [mul_le_mul_of_nonneg_right
    (h₁.trans (mul_le_mul_of_nonneg_left h₃ hz.le)) (Nat.cast_nonneg (α:=ℝ) n)]

theorem cover_loss (hd : 0 ≤ d) (hk : 0 ≤ κ) (hz : 0 < ζ) (hp : 1 ≤ P)
    (hc : 7*d ≤ ζ*((c:ℝ)+5)) :
    rankLoss c m J d κ ((n:ℝ)/m^2) ≤ 4*ζ*n := by
  have hk' : κ ≤ ζ*m := (le_max_right _ _).trans ((le_max_right _ _).trans U.coarse)
  have h₁ : ((c:ℝ)+2)*κ + 7*d*m ≤ 2*ζ*width c m := by
    unfold width
    push_cast
    linarith only [hk, mul_le_mul_of_nonneg_left hk' (by positivity : 0 ≤ (c:ℝ)+5),
      mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α:=ℝ) m)]
  unfold rankLoss
  linarith only [U.radial_loss hz, U.room hz, U.scaleOne,
    mul_le_mul_of_nonneg_left (U.small hp) hd,
    mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α:=ℝ) J),
    mul_le_mul_of_nonneg_left U.time_upper hz.le]

theorem margins {v s δ ℓ q : ℝ} (hd : 0 ≤ d) (hk : 0 ≤ κ) (hz : 0 < ζ)
    (hp : 1 ≤ P) (hc : 7*d ≤ ζ*((c:ℝ)+5)) (hg : δ+(18*d+7)*ζ ≤ s+v-d)
    (hl : ℓ ≤ scale n) (hq : q ≤ scale n) :
    Margins n c m J d κ v ((n:ℝ)/m^2) ζ s δ ℓ q := by
  have hT : scale n ≤ ζ*n := by
    linarith only [U.room hz, mul_nonneg hd (zero_le_one.trans U.scaleOne), U.scaleOne]
  have hj := U.time_short hz
  constructor
  · linarith only [hj, U.scaleOne, hq, U.room hz, hT, U.small hp,
      mul_le_mul_of_nonneg_left (U.small hp) hd]
  · linarith only [hj, Nat.cast_nonneg (α:=ℝ) J]
  · linarith only [hl, hT, hj, U.cover_loss hd hk hz hp hc,
      mul_le_mul_of_nonneg_right hg (Nat.cast_nonneg (α:=ℝ) n)]

end Block

end PinnedProfiles
