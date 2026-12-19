import ConditionalPowers.SchwartzLowPass
import Mathlib.Tactic
noncomputable section
open MeasureTheory Filter Topology
namespace ConditionalPowers.SchwartzWeak
open SchwartzLowPass
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]

/-- The signed dyadic Schwartz smoothings of *any* finite observed law tend
weakly to that law. No positivity of the original low-pass kernel is needed. -/
theorem dyadic (φ : SchwartzMap V ℝ) (hone : ∫ z,φ z = 1) (μ : Measure V) [IsFiniteMeasure μ]
    (u : V→ℝ) (hu : Continuous u) (B : ℝ) (hB : ∀ x,‖u x‖ ≤ B) :
    Tendsto (fun j : ℕ => ∫ x, u x * smooth φ ((2:ℝ)^j) μ x) atTop (𝓝 (∫ x,u x ∂μ)) := by
  let v (j : ℕ) (x z : V) := u (x+((2:ℝ)^j)⁻¹ • z)*φ z
  have hdual (j : ℕ) : (∫ x, u x * smooth φ ((2:ℝ)^j) μ x) = ∫ x, ∫ z, v j x z ∂volume ∂μ :=
    dual φ μ (by positivity) u hu B hB
  have hv (j : ℕ) : Continuous (fun p : V×V => v j p.1 p.2) :=
    (hu.comp (continuous_fst.add (continuous_const.smul continuous_snd))).mul (φ.continuous.comp continuous_snd)
  have hdom (j : ℕ) (x z : V) : ‖v j x z‖ ≤ B*‖φ z‖ := by
    dsimp only [v]; rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hB _) (norm_nonneg _)
  have hInt : Integrable (fun z : V => B*‖φ z‖) volume := φ.integrable.norm.const_mul B
  have hlim (x : V) : Tendsto (fun j : ℕ => ∫ z, v j x z) atTop (𝓝 (u x)) := by
    have h0 : Tendsto (fun j : ℕ => ((2:ℝ)^j)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
    have hpart (z : V) : Tendsto (fun j => v j x z) atTop (𝓝 (u x*φ z)) := by
      have hh : Tendsto (fun j : ℕ => x+((2:ℝ)^j)⁻¹ • z) atTop (𝓝 x) := by
        simpa using (tendsto_const_nhds (x:=x)).add (h0.smul_const z)
      exact (hu.continuousAt.tendsto.comp hh).mul_const (φ z)
    have h := tendsto_integral_of_dominated_convergence (fun z => B*‖φ z‖)
      (fun j => ((hv j).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      hInt (fun j => Eventually.of_forall (hdom j x)) (Eventually.of_forall hpart)
    simpa only [integral_const_mul,hone,mul_one] using h
  simp_rw [hdual]
  apply tendsto_integral_of_dominated_convergence (fun _ : V => ∫ z, B*‖φ z‖)
    (fun j => (hv j).measurable.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable)
    (integrable_const _) _ (Eventually.of_forall hlim)
  intro j
  exact Eventually.of_forall fun x => (norm_integral_le_integral_norm _).trans
    (integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
      hInt (Eventually.of_forall (hdom j x)))
end ConditionalPowers.SchwartzWeak
