import SemigroupLimits.ExponentialGap

/-!
# Real analyticity on the circle, via the periodic lift
-/

namespace SemigroupLimits

noncomputable section

def AnalyticWave (F : Wave) : Prop :=
  ∀ x : ℝ, AnalyticAt ℝ (fun t : ℝ => F (t : Point)) x

variable {G H : Wave}

theorem AnalyticWave.zero : AnalyticWave 0 := fun _ => analyticAt_const

theorem AnalyticWave.one : AnalyticWave 1 := fun _ => analyticAt_const

theorem AnalyticWave.add (hG : AnalyticWave G) (hH : AnalyticWave H) :
    AnalyticWave (G + H) := fun x => (hG x).add (hH x)

theorem AnalyticWave.mul (hG : AnalyticWave G) (hH : AnalyticWave H) :
    AnalyticWave (G * H) := fun x => (hG x).mul (hH x)

theorem AnalyticWave.smul (hG : AnalyticWave G) (c : ℂ) :
    AnalyticWave (c • G) := by
  intro x
  have hc : AnalyticAt ℝ (fun _ : ℝ => c) x := analyticAt_const
  exact hc.mul (hG x)

theorem AnalyticWave.conjugate (hG : AnalyticWave G) : AnalyticWave (star G) := by
  intro x
  exact (Complex.conjCLE.toContinuousLinearMap.analyticAt _).comp (hG x)

theorem AnalyticWave.exp (hG : AnalyticWave G) : AnalyticWave (NormedSpace.exp G) := by
  intro x
  simp_rw [exp_apply, Complex.exp_eq_exp_ℂ]
  exact (NormedSpace.exp_analytic (𝕂 := ℝ) _).comp (hG x)

theorem AnalyticWave.character (n : ℤ) : AnalyticWave (fourier n) := by
  intro x
  simp_rw [fourier_coe_apply, Complex.ofReal_one, div_one, Complex.exp_eq_exp_ℂ]
  have hc : AnalyticAt ℝ (fun _ : ℝ => 2 * (Real.pi : ℂ) * Complex.I * n) x :=
    analyticAt_const
  exact (NormedSpace.exp_analytic (𝕂 := ℝ) _).comp (hc.mul (Complex.ofRealCLM.analyticAt x))

theorem Modes.analytic {S : Set ℤ} (hg : Modes S G) : AnalyticWave G := by
  induction hg with
  | zero => exact .zero
  | @mode n _ c => exact (AnalyticWave.character n).smul c
  | add _ _ h₁ h₂ => exact h₁.add h₂

end
end SemigroupLimits
