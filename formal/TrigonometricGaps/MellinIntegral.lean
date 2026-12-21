import TrigonometricGaps.MellinIntegralDomination
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Convex.PathConnected

/-!
# A single-pole Mellin integral with phase

Euler's beta integral fixes the transform on the positive real axis.
Analytic continuation in the pole parameter on the slit plane then
determines the phase for every argument strictly between `-π` and `π`.
-/

noncomputable section
open Real Set MeasureTheory

namespace TrigonometricGaps.Mellin

private theorem positive_axis_closure {f g : ℂ → ℂ}
    (h : ∀ a : ℝ, 0 < a → f a = g a) :
    (1 : ℂ) ∈ closure ({z | f z = g z} \ {1}) := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  let a := 1 + ε / 2
  have ha : 1 < a := by dsimp [a]; linarith
  refine ⟨(a : ℂ), ⟨h a (zero_lt_one.trans ha), ?_⟩, ?_⟩
  · simp only [mem_singleton_iff]
    exact fun he => ha.ne' (Complex.ofReal_injective (he.trans Complex.ofReal_one.symm))
  · rw [dist_comm, dist_eq_norm, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr ha)]
    dsimp [a]
    linarith

/-- Continuation from positive parameters to the whole slit plane, using
the principal logarithm. -/
theorem kernel_integral {w : ℝ} (hw : 0 < w) (hw' : w < 1)
    {a : ℂ} (ha : a ∈ Complex.slitPlane) :
    (∫ u, kernel w a u) =
      (π / sin (π * w) : ℝ) * Complex.exp (((w - 1 : ℝ) : ℂ) * Complex.log a) := by
  let F (z : ℂ) := ∫ u, kernel w z u
  let G (z : ℂ) :=
    ((π / sin (π * w) : ℝ) : ℂ) * Complex.exp (((w - 1 : ℝ) : ℂ) * Complex.log z)
  have hF : AnalyticOnNhd ℂ F Complex.slitPlane :=
    (differentiable_kernel_integral hw hw').analyticOnNhd Complex.isOpen_slitPlane
  have hG : AnalyticOnNhd ℂ G Complex.slitPlane := by
    apply DifferentiableOn.analyticOnNhd _ Complex.isOpen_slitPlane
    intro z hz
    have hlog : DifferentiableAt ℂ Complex.log z := differentiableAt_id.clog hz
    exact (((hlog.const_mul ((w - 1 : ℝ) : ℂ)).cexp).const_mul
      ((π / sin (π * w) : ℝ) : ℂ)).differentiableWithinAt
  have hconnected : IsPreconnected Complex.slitPlane :=
    (Complex.starConvex_one_slitPlane.isPathConnected Complex.one_mem_slitPlane).isConnected.2
  have heq : ∀ r : ℝ, 0 < r → F r = G r := fun _ hr => kernel_real hw hw' hr
  exact hF.eqOn_of_preconnected_of_mem_closure hG hconnected Complex.one_mem_slitPlane
    (positive_axis_closure heq) ha

private theorem phase_mem {θ : ℝ} (ht : |θ| < π) :
    Complex.exp (θ * Complex.I) ∈ Complex.slitPlane := by
  apply Complex.expOpenPartialHomeomorph.map_source (x := (θ : ℂ) * Complex.I)
  change ((θ : ℂ) * Complex.I).im ∈ Ioo (-π) π
  simpa using (abs_lt.mp ht)

/-- Absolute integrability for a unit pole parameter off the cut. -/
theorem pole_integrable {w θ : ℝ} (hw : 0 < w) (hw' : w < 1) (ht : |θ| < Real.pi) :
    Integrable (fun u : ℝ =>
      (Real.exp (w * u) : ℂ) / ((Real.exp u : ℂ) + Complex.exp (θ * Complex.I))) :=
  kernel_integrable hw hw' (phase_mem ht)

/-- The Mellin transform in logarithmic coordinates. The sign of the
phase corresponds to the denominator `exp u + exp (i θ)`. -/
theorem pole_integral {w θ : ℝ} (hw : 0 < w) (hw' : w < 1) (ht : |θ| < Real.pi) :
    (∫ u : ℝ, (Real.exp (w * u) : ℂ) / ((Real.exp u : ℂ) + Complex.exp (θ * Complex.I))) =
      (Real.pi / Real.sin (Real.pi * w) : ℝ) * Complex.exp (((w - 1) * θ : ℝ) * Complex.I) := by
  have him : ((θ : ℂ) * Complex.I).im = θ := by simp
  have hθ := abs_lt.mp ht
  have hlog := Complex.log_exp (x := (θ : ℂ) * Complex.I)
    (by rw [him]; exact hθ.1) (by rw [him]; exact hθ.2.le)
  have h := kernel_integral hw hw' (phase_mem ht)
  rw [hlog, ← mul_assoc ((w - 1 : ℝ) : ℂ), ← Complex.ofReal_mul] at h
  exact h

end TrigonometricGaps.Mellin
