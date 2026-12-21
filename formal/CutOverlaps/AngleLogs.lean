import CutOverlaps.SlopeReading
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-! Base-two logarithmic modulus on a dyadic derivative annulus. -/

noncomputable section
namespace CutOverlaps.Angles

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {R : ℝ} {z w : 𝕜}

def radial (z : 𝕜) := Real.log ‖z‖ / Real.log 2

theorem log_half : (1:ℝ)/2 ≤ Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (show 0 < (2:ℝ)⁻¹ by norm_num)
  rw [Real.log_inv] at h
  linarith only [h]

theorem live_norm (h : 1 ≤ R*‖z‖) : 0 < ‖z‖ := by
  refine (norm_nonneg z).lt_of_ne ?_
  intro eq
  rw [←eq,mul_zero] at h
  exact one_ne_zero (le_antisymm h zero_le_one)

theorem log_upper (hz : 1 ≤ R*‖z‖) (hw : 1 ≤ R*‖w‖) :
    Real.log ‖z‖ - Real.log ‖w‖ ≤ R * ‖z-w‖ := by
  have a := live_norm hz
  have b := live_norm hw
  rw [←Real.log_div a.ne' b.ne']
  refine (Real.log_le_sub_one_of_pos (div_pos a b)).trans ?_
  rw [sub_le_iff_le_add,div_le_iff₀ b]
  have le := (sub_le_iff_le_add.mpr (norm_le_norm_sub_add z w))
  have aux := mul_le_mul_of_nonneg_right hw (norm_nonneg (z-w))
  linarith only [le,aux]

theorem radial_lipschitz (nn : 0 ≤ R) (hz : 1 ≤ R*‖z‖) (hw : 1 ≤ R*‖w‖) :
    |radial z-radial w| ≤ 2*R*‖z-w‖ := by
  have a := log_upper hz hw
  have b := log_upper hw hz
  rw [norm_sub_rev] at b
  rw [radial,radial,←sub_div,abs_div,abs_of_pos
    (show 0 < Real.log 2 from (by norm_num : (0:ℝ) < 1/2).trans_le log_half)]
  rw [div_le_iff₀ (show 0 < Real.log 2 from (by norm_num : (0:ℝ) < 1/2).trans_le log_half)]
  have high := mul_le_mul_of_nonneg_left log_half
    (show 0 ≤ 2*R*‖z-w‖ by positivity)
  exact abs_le.mpr ⟨by linarith only [high,b],by linarith only [high,a]⟩

theorem radial_bound (nn : 0 ≤ R) (lo : 1 ≤ R*‖z‖) (hi : ‖z‖ ≤ R) :
    |radial z| ≤ 2*R := by
  have p := live_norm lo
  have top := (Real.log_le_sub_one_of_pos p).trans (by linarith only [hi] : ‖z‖-1 ≤ R)
  have bot := Real.log_le_sub_one_of_pos (inv_pos.mpr p)
  rw [Real.log_inv] at bot
  have le : ‖z‖⁻¹ ≤ R := (inv_le_iff_one_le_mul₀ p).mpr lo
  have logpos := (by norm_num : (0:ℝ) < 1/2).trans_le log_half
  rw [radial,abs_div,abs_of_pos logpos,div_le_iff₀ logpos]
  have high := mul_le_mul_of_nonneg_left log_half (show 0 ≤ 2*R by positivity)
  exact abs_le.mpr ⟨by linarith only [high,bot,le],by linarith only [high,top]⟩

theorem radial_scale (two : ‖(2:𝕜)‖ = 2) (v : ℕ) (live : 1 ≤ R*‖(2:𝕜)^v*z‖) :
    radial ((2:𝕜)^v*z) = v + radial z := by
  have nz : ‖z‖ ≠ 0 := by
    intro bad
    rw [norm_mul,bad,mul_zero,mul_zero] at live
    exact one_ne_zero (le_antisymm live zero_le_one)
  have logpos := (by norm_num : (0:ℝ) < 1/2).trans_le log_half
  rw [radial,radial,norm_mul,norm_pow,two,Real.log_mul (by positivity) nz,Real.log_pow,add_div,
    mul_div_cancel_right₀ _ logpos.ne']

end CutOverlaps.Angles
