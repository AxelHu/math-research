import ConditionalPowers.GaussianTestCap
import ConditionalPowers.GaussianTestTail
import ConditionalPowers.GaussianInterpolation

/-! The quantitative one-block Gaussian test from a genuine
small-ball cap and a Gaussian tail, with the manuscript's interpolation
loss and scale exponent made explicit. -/
noncomputable section
namespace ConditionalPowers.GaussianTestCombined
open MeasureTheory Set Metric GaussianMajorant GaussianTestCap GaussianTestTail GaussianInterpolation
open scoped ENNReal NNReal
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

theorem gaussian_test_combined (μ : Measure V) (hμ : μ univ≤1) (y : V)
    {s : ℝ≥0} (hs : 0<s) {a m β ε A C : ℝ}
    (ha : 0<a) (hm : 0<m) (hβ : β≤a/(s:ℝ)^2)
    (hA : 0≤A) (hC : 0≤C) (hε : 0≤ε) (hεd : ε≤(Module.finrank ℝ V:ℝ))
    (hd : 0<(Module.finrank ℝ V:ℝ))
    (hGeo : Real.exp (-a*m^2)*2^Module.finrank ℝ V<1)
    (hball : ∀ z, μ (closedBall z s)≤ENNReal.ofReal (A*(s:ℝ)^Module.finrank ℝ V))
    (htail : μ {x | ‖y‖/2<‖x‖}≤ENNReal.ofReal C*ENNReal.ofReal (Real.exp (-β*‖y‖^2/4))) :
    let d := (Module.finrank ℝ V:ℝ)
    let θ := 1-ε/d
    let B := 3^Module.finrank ℝ V * (1+2*m)^Module.finrank ℝ V*A /
      (1-Real.exp (-a*m^2)*2^Module.finrank ℝ V)
    (∫⁻ x,ENNReal.ofReal (Real.exp (-a*dist y x^2/(s:ℝ)^2)) ∂μ) ≤
      ENNReal.ofReal ((B^θ*(1+C)^(1-θ))*(s:ℝ)^(d-ε)*Real.exp (-((β/4)*ε/d)*‖y‖^2)) := by
  dsimp only
  let n := Module.finrank ℝ V
  let d : ℝ := n
  let G := Real.exp (-a*m^2)*2^n
  have hG : 0≤G := by dsimp only [G]; positivity
  have hG' : 0<1-G := sub_pos.mpr hGeo
  let B := (3^n*(1+2*m)^n*A)/(1-G)
  have hB : 0≤B := by dsimp only [B]; positivity
  let T := ∫⁻ x,ENNReal.ofReal (Real.exp (-a*dist y x^2/(s:ℝ)^2)) ∂μ
  have hTail := gaussian_test_tail μ hμ y ha.le hβ (ENNReal.ofReal C) htail
  have hTail' : T≤ENNReal.ofReal ((1+C)*Real.exp (-(β/4)*‖y‖^2)) := by
    change T≤_ at hTail
    rw [show -β*‖y‖^2/4= -(β/4)*‖y‖^2 by ring,← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add zero_le_one hC,← ENNReal.ofReal_mul (add_nonneg zero_le_one hC)] at hTail
    exact hTail
  have hT : T<∞ := hTail'.trans_lt ENNReal.ofReal_lt_top
  have hBall := gaussian_test_cap μ y hs ha hm _ hball
  have hBall' : T≤ENNReal.ofReal (B*(s:ℝ)^d) := by
    change T≤_ at hBall
    have hG'' : ENNReal.ofReal (Real.exp (-a*m^2))*ENNReal.ofReal (2^n)=ENNReal.ofReal G := by
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
    rw [hG'',← ENNReal.ofReal_one,← ENNReal.ofReal_sub 1 hG,← ENNReal.ofReal_inv_of_pos hG'] at hBall
    rw [← ENNReal.ofReal_mul (by positivity : 0≤(1+2*m)^n),
      ← ENNReal.ofReal_mul (by positivity : 0≤(3:ℝ)^n),
      ← ENNReal.ofReal_mul (by positivity)] at hBall
    refine hBall.trans_eq ?_
    congr 1
    unfold B
    rw [Real.rpow_natCast]
    ring
  have hR : 0<(s:ℝ) := by exact_mod_cast hs
  have hT' := gaussian_test_interpolation (x:=T.toReal)
    (C:=B) (D:=1+C) (σ:=(s:ℝ)) (l:=d) (ε:=ε) (β:=β/4) (y:=‖y‖^2)
    ENNReal.toReal_nonneg hB (by positivity) hR hd hε hεd
    (by simpa only [ENNReal.toReal_ofReal (show 0≤B*(s:ℝ)^d by positivity)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hBall')
    (by simpa only [ENNReal.toReal_ofReal (show 0≤(1+C)*Real.exp (-(β/4)*‖y‖^2) by positivity)]
      using ENNReal.toReal_mono ENNReal.ofReal_ne_top hTail')
  have H := ENNReal.ofReal_le_ofReal hT'
  rw [ENNReal.ofReal_toReal hT.ne] at H
  exact H

end ConditionalPowers.GaussianTestCombined
