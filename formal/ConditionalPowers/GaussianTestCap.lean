import ConditionalPowers.GaussianAtomic

/-! The Gaussian test from the manuscript is bounded by the actual
one-scale ball cap, using a fixed enlargement to make the dyadic
series summable even when the Gaussian decay parameter is small. -/
noncomputable section
namespace ConditionalPowers.GaussianTestCap
open MeasureTheory Metric GaussianAtomic DyadicEnergy GaussianMajorant BallCover
open scoped ENNReal NNReal
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

theorem gaussian_test_cap (μ : Measure V) (y : V) {r : ℝ≥0} (hr : 0<r) {a m : ℝ}
    (ha : 0<a) (hm : 0<m) (A : ℝ≥0∞)
    (hA : ∀ z, μ (closedBall z r) ≤ A) :
    (∫⁻ x,ENNReal.ofReal (Real.exp (-a*dist y x^2/(r:ℝ)^2)) ∂μ) ≤
      (ENNReal.ofReal (3^Module.finrank ℝ V) * (ENNReal.ofReal ((1+2*m)^Module.finrank ℝ V)*A)) *
      (1-ENNReal.ofReal (Real.exp (-a*m^2))*ENNReal.ofReal (2^Module.finrank ℝ V))⁻¹ := by
  let R : ℝ≥0 := ⟨(r:ℝ)*m,by positivity⟩
  have hr' : 0<(r:ℝ) := by exact_mod_cast hr
  have hR' : 0<(R:ℝ) := mul_pos hr' hm
  have hR : 0<R := by exact_mod_cast hR'
  let b := Real.pi^2*(r:ℝ)^2/a
  have hb : 0<b := by dsimp only [b]; positivity
  have hB : 0<strength b (Module.finrank ℝ V) := by unfold strength; positivity
  have hs (c : ℝ) : -Real.pi^2*c^2/b= -a*c^2/(r:ℝ)^2 := by
    dsimp only [b]
    field_simp
  have hDecay0 : -Real.pi^2*(R:ℝ)^2/b = -a*m^2 := by
    rw [hs]
    change -a*((r:ℝ)*m)^2/(r:ℝ)^2 = _
    field_simp
  let B := ENNReal.ofReal ((1+2*m)^Module.finrank ℝ V)*A
  have hBall (z : V) : μ (closedBall z R)≤B := by
    have H := measure_closedBall_enlarge μ z (R:ℝ) hR'.le r hr A hA
    have e : 1+2*(R:ℝ)/(r:ℝ)=1+2*m := by
      change 1+2*((r:ℝ)*m)/(r:ℝ)=_
      field_simp
    rw [e] at H
    exact H
  let K (x : V) := ENNReal.ofReal (Real.exp (-a*dist y x^2/(r:ℝ)^2))
  have hK (x : V) : K x≤1 :=
    ENNReal.ofReal_le_one.mpr (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) (sq_nonneg _)) (sq_nonneg _)))
  have hd (n : ℕ) (x : V) (hx : x∉closedBall y ((R:ℝ)*(2:ℝ)^n)) :
      K x≤1*(ENNReal.ofReal (Real.exp (-a*m^2)))^(n+1) := by
    have H := kernel_dyadic hb hR' y x n hx
    rw [hDecay0] at H
    change strength b (Module.finrank ℝ V)*Real.exp (-Real.pi^2*dist y x^2/b)≤_ at H
    rw [hs] at H
    have h := (mul_le_mul_iff_of_pos_left hB).mp H
    rw [one_mul,← ENNReal.ofReal_pow (Real.exp_nonneg _)]
    exact ENNReal.ofReal_le_ofReal h
  have H := lintegral_kernel_shell μ K y hR' (C:=1)
    (dyadic_cap μ hR B hBall y) hK hd
  simpa only [K,B,one_mul] using H

end ConditionalPowers.GaussianTestCap
