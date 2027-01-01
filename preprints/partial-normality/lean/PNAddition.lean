import PNProbability

/-! # Adding an independent real displacement -/

noncomputable section
open Finset
open scoped Classical

namespace Normality

open MeasureTheory
open scoped ComplexConjugate

/-- This formulation includes arbitrary translations. The two laws are
convolved after scaling the digit series. -/
def translated (b d : ℕ) (σ τ μ : Measure ℝ) : Prop :=
  ∀ f : ℝ → ℂ, Continuous f → (∀ x, ‖f x‖ ≤ 1) →
    (∫ x, f x ∂μ) = ∫ y, ∫ x, f (x/(b:ℝ)^d+y) ∂σ ∂τ

theorem translated.bound {b d : ℕ} {σ τ μ : Measure ℝ} [IsProbabilityMeasure τ]
    (h : translated b d σ τ μ) (t : ℝ) :
    ‖fourier μ t‖ ≤ ‖fourier σ (t/(b:ℝ)^d)‖ := by
  have e (y : ℝ) : (∫ x, wave (t*(x/(b:ℝ)^d+y)) ∂σ) =
      fourier σ (t/(b:ℝ)^d) * wave (t*y) := by
    have f (x : ℝ) : wave (t*(x/(b:ℝ)^d+y)) =
        wave (t/(b:ℝ)^d*x) * wave (t*y) := by
      rw [← wave_add]
      congr 1
      ring
    simp_rw [f]
    exact integral_mul_const (wave (t*y)) (fun x => wave (t/(b:ℝ)^d*x))
  have eq : fourier μ t = fourier σ (t/(b:ℝ)^d)*fourier τ t := by
    have eq := h (fun x => wave (t*x))
      (wave_cont.comp (continuous_const.mul continuous_id)) (fun x => (wave_unit _).le)
    simp_rw [e] at eq
    exact eq.trans (integral_const_mul _ (fun y => wave (t*y)))
  rw [eq,norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (fourier_le _ _)

end Normality
