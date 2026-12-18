import ConditionalPowers.GaussianTestCap

/-! The Gaussian test h(Y) inherits Gaussian tails from the actual
normalized centered residual. Split at half the target's norm. -/
noncomputable section
namespace ConditionalPowers.GaussianTestTail
open MeasureTheory Set Metric
open scoped ENNReal
variable {V : Type*} [NormedAddCommGroup V] [MeasurableSpace V] [BorelSpace V]

theorem gaussian_test_tail (μ : Measure V) (hμ : μ univ≤1) (y : V)
    {a s β : ℝ} (ha : 0≤a) (hβ : β≤a/s^2) (C : ℝ≥0∞)
    (hh : μ {x | ‖y‖/2<‖x‖}≤C*ENNReal.ofReal (Real.exp (-β*‖y‖^2/4))) :
    (∫⁻ x,ENNReal.ofReal (Real.exp (-a*dist y x^2/s^2)) ∂μ)≤
      (1+C)*ENNReal.ofReal (Real.exp (-β*‖y‖^2/4)) := by
  let E := {x : V | ‖y‖/2<‖x‖}
  let B := ENNReal.ofReal (Real.exp (-β*‖y‖^2/4))
  have hE : MeasurableSet E := measurableSet_lt measurable_const continuous_norm.measurable
  have hPt (x : V) : ENNReal.ofReal (Real.exp (-a*dist y x^2/s^2)) ≤
      B+E.indicator (fun _=>1) x := by
    by_cases hx : x∈E
    · rw [indicator_of_mem hx]
      refine ENNReal.ofReal_le_one.mpr (Real.exp_le_one_iff.mpr ?_) |>.trans (le_add_of_nonneg_left (zero_le B))
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) (sq_nonneg _)) (sq_nonneg _)
    · rw [indicator_of_notMem hx,add_zero]
      have hX : ‖x‖≤‖y‖/2 := le_of_not_gt hx
      have hD : ‖y‖/2≤dist y x := by
        have h := norm_sub_norm_le y x
        rw [← dist_eq_norm] at h
        linarith
      have hD' := pow_le_pow_left₀ (by positivity : 0≤‖y‖/2) hD 2
      have ha' : 0≤a/s^2 := div_nonneg ha (sq_nonneg _)
      have hZ := mul_le_mul_of_nonneg_left hD' ha'
      have hZ' := mul_le_mul_of_nonneg_right hβ (sq_nonneg (‖y‖/2))
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      rw [show -a*dist y x^2/s^2= -(a/s^2)*dist y x^2 by ring]
      nlinarith only [hZ,hZ']
  calc
    _ ≤ ∫⁻ x,B+E.indicator (fun _=>1) x ∂μ := lintegral_mono hPt
    _ = B*μ univ+μ E := by
      rw [lintegral_add_left measurable_const,lintegral_const,lintegral_indicator_const hE,one_mul]
    _ ≤ B*1+C*B := add_le_add (mul_le_mul_right hμ _) hh
    _ = _ := by rw [add_mul,mul_one,one_mul]

end ConditionalPowers.GaussianTestTail
