import CriticalAbsorption.FiniteSpectrum

/-!
# A bound uniform over small scales and arbitrary retained marks

First select a fixed cutoff in the original displacement variable.
Only then shrink k. The distribution of the retention factor may
change arbitrarily with k and may depend on the displacement.
-/

namespace CriticalAbsorption

open MeasureTheory Set Real Filter Topology

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The finite-variance step under the weighted law Q. -/
structure Centered (μ : Measure Ω) where
  X : Ω → ℝ
  measurable : Measurable X
  square : Integrable (fun ω ↦ X ω ^ 2) μ
  mean_zero : ∫ ω, X ω ∂μ = 0
  nondegenerate : 0 < ∫ ω, X ω ^ 2 ∂μ

structure Mark (μ : Measure Ω) where
  value : Ω → ℝ
  measurable : Measurable value
  allowed : ∀ ω, value ω ∈ Icc (0 : ℝ) 1

def Mark.cost (G : Mark μ) := ∫ ω, 1 - G.value ω ∂μ

def noDiscard (μ : Measure Ω) : Mark μ :=
  ⟨fun _ ↦ 1, measurable_const, fun _ ↦ ⟨zero_le_one, le_rfl⟩⟩

namespace Centered

variable (D : Centered μ)

def variance := ∫ ω, D.X ω ^ 2 ∂μ

def scaled (k : ℝ) (G : Mark μ) : Step μ where
  X ω := k * D.X ω
  G := G.value
  mx := measurable_const.mul D.measurable
  mg := G.measurable
  mark := G.allowed
  sq := by simpa only [mul_pow] using D.square.const_mul (k^2)
  center := by rw [integral_const_mul, D.mean_zero, mul_zero]

def third (k : ℝ) := ∫ ω, D.X ω ^ 2 * min |k * D.X ω| 1 ∂μ

def fourth (k : ℝ) := ∫ ω, D.X ω ^ 2 * (min |k * D.X ω| 1)^2 ∂μ

theorem scaled_variance (k : ℝ) (G : Mark μ) :
    (D.scaled k G).second = k^2 * D.variance := by
  simp only [Step.second, scaled, mul_pow, integral_const_mul, variance]

theorem scaled_third (k : ℝ) (G : Mark μ) :
    (D.scaled k G).third = k^2 * D.third k := by
  simp only [Step.third, scaled, thirdCost, mul_pow, mul_assoc, integral_const_mul, third]

theorem scaled_fourth (k : ℝ) (G : Mark μ) :
    (D.scaled k G).fourth = k^2 * D.fourth k := by
  simp only [Step.fourth, scaled, fourthGain, mul_pow, mul_assoc, integral_const_mul, fourth]

theorem scaled_tail {k : ℝ} (hk : 0 < k) (G : Mark μ) (a : ℝ) :
    (D.scaled k G).tail (k*a) = k^2 * (D.scaled 1 (noDiscard μ)).tail a := by
  simp only [Step.tail, scaled, tailSquare, abs_mul, abs_of_pos hk, one_mul,
    mul_lt_mul_iff_right₀ hk, mul_pow, ← integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun ω ↦ by by_cases h : a < |D.X ω| <;> simp [h]

theorem third_tendsto : Tendsto D.third (𝓝 0) (𝓝 0) := by
  have hmeas (k : ℝ) : Measurable (fun ω ↦ D.X ω^2 * min |k*D.X ω| 1) :=
    (D.measurable.pow_const 2).mul
      ((continuous_abs.measurable.comp (measurable_const.mul D.measurable)).min measurable_const)
  have he : (∫ _ : Ω, (0 : ℝ) ∂μ) = 0 := by simp
  conv_rhs => rw [← he]
  refine tendsto_integral_filter_of_dominated_convergence (fun ω ↦ D.X ω ^ 2)
    (Eventually.of_forall fun k ↦ (hmeas k).aestronglyMeasurable) ?_ D.square ?_
  · exact Eventually.of_forall fun k ↦ Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ D.X ω ^ 2 * min |k*D.X ω| 1)]
      exact mul_le_of_le_one_right (sq_nonneg _) (min_le_right _ _)
  · refine Eventually.of_forall fun ω ↦ ?_
    have hc : Continuous (fun k : ℝ ↦ D.X ω ^ 2 * min |k*D.X ω| 1) := by fun_prop
    simpa using hc.tendsto 0

variable [IsProbabilityMeasure μ]

/-- Uniform finite scale estimate. The logarithmic bound includes
a positive tail remainder and the actual loss from the marks. -/
theorem spectral (D : Centered μ) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ (k : ℝ), 0 < k → k ≤ δ →
      ∀ G : Mark μ, G.cost ≤ k^2 * D.variance / 1000000 →
      ∃ t rate : ℝ, |t| ≤ 1/4 ∧
        |t| ≤ 16 * (D.third k + G.cost / k^2) / D.variance ∧
        (D.scaled k G).sine t = 0 ∧ 0 < rate ∧
        -(k^2 * D.variance) / 2 + k^2 * D.fourth k / 256 -
          641 * G.cost - C*k^4 ≤ log rate ∧
        ∀ y ∈ Icc (0 : ℝ) π, rate * wave t y ≤
          ∫ ω, G.value ω * survivingWave t (y + k*D.X ω) ∂μ := by
  let base := D.scaled 1 (noDiscard μ)
  have hm : 0 < D.variance := D.nondegenerate
  obtain ⟨L, hL⟩ := (base.tail_tendsto.eventually_lt_const
    (by positivity : 0 < D.variance / 1000000)).exists
  let δ := min 1 (min (1 / (2 * D.variance)) (1 / (256 * ((L : ℝ) + 1))))
  let C := 2560 * L^2 * D.variance + 2 * D.variance^2
  refine ⟨δ, C, by unfold δ; positivity, by unfold C; positivity, ?_⟩
  intro k hk hk' G hg
  have h1 : k ≤ 1 := hk'.trans (min_le_left _ _)
  have h2 : k ≤ 1 / (2 * D.variance) :=
    hk'.trans ((min_le_right _ _).trans (min_le_left _ _))
  have h3 : k ≤ 1 / (256 * ((L : ℝ) + 1)) :=
    hk'.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hs : (D.scaled k G).second ≤ 1/2 := by
    rw [D.scaled_variance]
    nlinarith [(le_div_iff₀ (by positivity : 0 < 2*D.variance)).mp h2,
      mul_le_mul_of_nonneg_right (show k^2 ≤ k by nlinarith) hm.le]
  have ha : k * L ≤ (1 : ℝ)/256 := by
    linarith [(le_div_iff₀ (by positivity : 0 < 256 * ((L : ℝ)+1))).mp h3]
  have ht : (D.scaled k G).tail (k * L) ≤ (D.scaled k G).second / 1000000 := by
    rw [D.scaled_tail hk, D.scaled_variance, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hL.le (sq_nonneg _)
  have he := (D.scaled k G).finite_spectral
    (by rw [D.scaled_variance]; positivity) hs (by positivity) ha ht
    (by rw [D.scaled_variance]; exact hg)
  obtain ⟨t, r, hsmall, hb, hz, hp, hlog, hi⟩ := he
  have hcost : (D.scaled k G).loss = G.cost := rfl
  rw [D.scaled_variance, D.scaled_third, hcost] at hb
  rw [D.scaled_variance, D.scaled_fourth, hcost] at hlog
  refine ⟨t, r, hsmall, hb.trans_eq ?_, hz, hp, le_trans (le_of_eq ?_) hlog, hi⟩
  · field_simp
  · unfold C
    ring

end Centered

end

end CriticalAbsorption
