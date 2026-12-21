import PinnedProfiles.Block

/-! Uniform room on each block for the middle cut and exceptional-step budgets. -/

noncomputable section
open Finset SpreadProjections
open scoped Classical

namespace PinnedProfiles


namespace Block

variable {n D₀ c m J : ℕ} {ζ d κ P : ℝ}
  (U : Block n D₀ c m J ζ d κ P)

include U

theorem time_upper : (J:ℝ) * width c m ≤ n := by
  linarith only [U.window.paying_time,Nat.cast_nonneg (α:=ℝ) D₀]

theorem time_short (hz : 0 < ζ) : (J:ℝ) ≤ ζ*n := by
  have hm : 1 ≤ ζ*m := (le_max_left _ _).trans U.coarse
  have hm' : (m:ℝ) ≤ width c m := by exact_mod_cast width_ge c m
  have hb := hm.trans (mul_le_mul_of_nonneg_left hm' hz.le)
  linarith only [mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α:=ℝ) J),
    mul_le_mul_of_nonneg_left U.time_upper hz.le]

theorem small (hp : 1 ≤ P) : (width c m:ℝ) ≤ scale n := width_small hp U.slow

theorem room (hz : 0 < ζ) : (d+3)*scale n ≤ ζ*n := scale_absorb U.scaleOne hz U.space

theorem width_room (hd : 0 ≤ d) (hz : 0 < ζ) (hp : 1 ≤ P) :
    3*(width c m:ℝ) ≤ ζ*n := by
  linarith only [U.small hp, U.room hz, mul_nonneg hd (zero_le_one.trans U.scaleOne)]

theorem early (hd : 0 ≤ d) (hz : 0 < ζ) (hz' : 18*ζ ≤ 1) (hp : 1 ≤ P) :
    (D₀:ℝ) + width c m ≤ n/3 := by
  linarith only [U.width_room hd hz hp, U.depth,
    mul_le_mul_of_nonneg_right hz' (Nat.cast_nonneg (α:=ℝ) n), Nat.cast_nonneg (α:=ℝ) n]

theorem enough (hd : 0 ≤ d) (hz : 0 < ζ) (hz' : 18*ζ ≤ 1) (hp : 1 ≤ P) :
    1 ≤ ζ*J := by
  apply le_of_mul_le_mul_right _ U.window.width_pos
  have ht := U.window.enough_time (U.early hd hz hz' hp)
  linarith only [U.width_room hd hz hp, U.window.width_pos,
    mul_le_mul_of_nonneg_left ht hz.le]

end Block

end PinnedProfiles
