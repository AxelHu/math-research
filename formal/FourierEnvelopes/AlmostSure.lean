import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith

/-!
# Passing from a uniform inverse grid-size estimate to almost sure limits
-/

namespace FourierEnvelopes

noncomputable section
open MeasureTheory Filter
open scoped ENNReal NNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem summable_ae {F : ℕ → Ω → ℝ} (hint : ∀ n, Integrable (F n) μ)
    (hn : ∀ n x, 0 ≤ F n x) (hs : Summable (fun n => ∫ x, F n x ∂μ)) :
    ∀ᵐ x ∂μ, Summable (fun n => F n x) := by
  let g (n : ℕ) (x : Ω) := ENNReal.ofReal (F n x)
  have hg (n : ℕ) : AEMeasurable (g n) μ := (hint n).aemeasurable.ennreal_ofReal
  have hfin : ∫⁻ x, ∑' n, g n x ∂μ ≠ ⊤ := by
    rw [lintegral_tsum hg]
    have he (n : ℕ) : ∫⁻ x, g n x ∂μ = ENNReal.ofReal (∫ x, F n x ∂μ) :=
      (ofReal_integral_eq_lintegral_ofReal (hint n) (Eventually.of_forall (hn n))).symm
    simp_rw [he]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => integral_nonneg (hn n)) hs]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_lt_top' (AEMeasurable.ennreal_tsum hg) hfin] with x hx
  let a (n : ℕ) : ℝ≥0 := ⟨F n x, hn n x⟩
  have he (n : ℕ) : g n x = (a n : ℝ≥0∞) := @ENNReal.ofReal_coe_nnreal (a n)
  simp_rw [he] at hx
  exact NNReal.summable_coe.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mp hx.ne)

theorem grid_ae {Z : ℕ → Ω → ℂ} {m : ℕ → ℝ} {K : ℝ}
    (hint : ∀ n, Integrable (fun x => ‖Z n x‖^2) μ)
    (hE : ∀ n, ∫ x, ‖Z n x‖^2 ∂μ ≤ K / m n)
    (hs : Summable (fun n => (m n)⁻¹)) :
    ∀ᵐ x ∂μ, Tendsto (fun n => Z n x) atTop (𝓝 0) := by
  have he : Summable (fun n => ∫ x, ‖Z n x‖^2 ∂μ) :=
    Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => sq_nonneg _)
      (fun n => by simpa only [div_eq_mul_inv] using hE n) (hs.mul_left K)
  filter_upwards [summable_ae hint (fun _ _ => sq_nonneg _) he] with x hx
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  filter_upwards [hx.tendsto_atTop_zero.eventually (gt_mem_nhds (pow_pos hε 2))] with n hn
  rw [dist_zero_right]
  change ‖Z n x‖^2 < ε^2 at hn
  nlinarith [norm_nonneg (Z n x)]

end
end FourierEnvelopes
