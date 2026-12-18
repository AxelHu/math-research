import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Turning a uniform Gaussian tail and a small-ball gain into a
single Gaussian test estimate for the backward iteration. -/
noncomputable section
namespace ConditionalPowers.GaussianInterpolation
open Real

theorem mix_two_bounds {x A B θ : ℝ} (hx : 0≤x) (hA : x≤A) (hB : x≤B)
    (hθ : 0≤θ) (hθ1 : θ≤1) :
    x≤A^θ*B^(1-θ) := by
  rcases hx.eq_or_lt with h | h
  · rw [← h]
    exact mul_nonneg (Real.rpow_nonneg (h ▸ hA) _) (Real.rpow_nonneg (h ▸ hB) _)
  · calc
      _ = x^θ*x^(1-θ) := by rw [← Real.rpow_add h,add_sub_cancel,Real.rpow_one]
      _ ≤ _ := mul_le_mul (Real.rpow_le_rpow hx hA hθ) (Real.rpow_le_rpow hx hB (sub_nonneg.mpr hθ1))
        (Real.rpow_nonneg hx _) (Real.rpow_nonneg (hx.trans hA) _)

theorem gaussian_test_interpolation {x C D σ l ε β y : ℝ}
    (hx : 0≤x) (hC : 0≤C) (hD : 0≤D) (hσ : 0<σ) (hl : 0<l)
    (hε : 0≤ε) (hεl : ε≤l)
    (hSmall : x≤C*σ^l) (hTail : x≤D*exp (-β*y)) :
    let θ := 1-ε/l
    x≤(C^θ*D^(1-θ))*σ^(l-ε)*exp (-(β*ε/l)*y) := by
  dsimp only
  let θ := 1-ε/l
  have hθ : 0≤θ := sub_nonneg.mpr ((div_le_one hl).mpr hεl)
  have hθ1 : θ≤1 := sub_le_self _ (div_nonneg hε hl.le)
  refine (mix_two_bounds hx hSmall hTail hθ hθ1).trans_eq ?_
  rw [Real.mul_rpow hC (Real.rpow_nonneg hσ.le _),Real.mul_rpow hD (exp_pos _).le,
    ← Real.rpow_mul hσ.le,← exp_mul]
  have hPow : l*θ=l-ε := by dsimp only [θ]; field_simp
  have hExp : -β*y*(1-θ)=-(β*ε/l)*y := by dsimp only [θ]; ring
  rw [hPow,hExp]
  ring

end ConditionalPowers.GaussianInterpolation
