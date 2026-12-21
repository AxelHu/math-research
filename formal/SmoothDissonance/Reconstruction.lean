import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic.Positivity

/-! An absolute continuity test for real bands. In the application the
initial term is a low pass, the subsequent terms are signed bands, and
the partial sums tested against a bounded continuous function converge
by the approximate identity. No positivity of a band is required. -/

open Filter Topology MeasureTheory BoundedContinuousFunction
namespace SmoothDissonance.Reconstruction

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
variable {μ ν : Measure X} [IsFiniteMeasure μ]

/-- Uniform control of a series of tested signed densities. -/
theorem series (f : ℕ → X → ℝ) (hf : ∀ n, Integrable (f n) ν)
    (hs : Summable fun n => ∫ x, ‖f n x‖ ∂ν)
    (φ : ℕ → X → ℝ) (hc : ∀ n, Continuous (φ n)) (hb : ∀ n x, ‖φ n x‖ ≤ 1)
    (hlim : ∀ᵐ x ∂ν, Tendsto (fun n => φ n x) atTop (𝓝 0)) :
    Tendsto (fun n => ∑' i, ∫ x, φ n x * f i x ∂ν) atTop (𝓝 0) := by
  have hle (n i : ℕ) : ∀ᵐ x ∂ν, ‖φ n x * f i x‖ ≤ ‖f i x‖ := by
    filter_upwards with x
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hb n x)
  have hi (i : ℕ) : Tendsto (fun n => ∫ x, φ n x * f i x ∂ν) atTop (𝓝 0) := by
    have t := tendsto_integral_of_dominated_convergence (μ := ν)
      (F := fun n x => φ n x * f i x) (f := fun _ => 0) (fun x => ‖f i x‖)
      (fun n => (hc n).aestronglyMeasurable.mul (hf i).aestronglyMeasurable)
      (hf i).norm (fun n => hle n i)
    have point : ∀ᵐ x ∂ν, Tendsto (fun n => φ n x * f i x) atTop (𝓝 0) := by
      filter_upwards [hlim] with x hx
      simpa using hx.mul_const (f i x)
    simpa using t point
  have hall := tendsto_tsum_of_dominated_convergence
    (f := fun n i => ∫ x, φ n x * f i x ∂ν) (g := fun _ => 0) hs hi
    (Eventually.of_forall fun n i => norm_integral_le_of_norm_le (hf i).norm (hle n i))
  simpa using hall

/-- Weak convergence of the telescoped bands and summability of their
L¹ norms imply actual absolute continuity of the limiting measure. -/
theorem absolutelyContinuous [μ.WeaklyRegular]
    (f : ℕ → X → ℝ) (hf : ∀ n, Integrable (f n) ν)
    (hs : Summable fun n => ∫ x, ‖f n x‖ ∂ν)
    (hweak : ∀ φ : X → ℝ, Continuous φ → (∀ x, ‖φ x‖ ≤ 1) →
      Tendsto (fun n => ∑ i ∈ Finset.range n, ∫ x, φ x * f i x ∂ν)
        atTop (𝓝 (∫ x, φ x ∂μ))) : μ ≪ ν := by
  apply Measure.AbsolutelyContinuous.mk
  intro A hA hzero
  by_contra hpos
  obtain ⟨K, hsub, hK, hKpos⟩ :=
    hA.exists_lt_isClosed_of_ne_top (measure_ne_top μ A) (pos_of_ne_zero hpos)
  let δ := fun n : ℕ => 1 / ((n : ℝ) + 1)
  have hp (n : ℕ) : 0 < δ n := by dsimp [δ]; positivity
  have hv : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let φ := fun n x => (thickenedIndicator (hp n) K x : ℝ)
  have hc (n : ℕ) : Continuous (φ n) := by unfold φ; fun_prop
  have hb (n : ℕ) (x : X) : ‖φ n x‖ ≤ 1 := by
    simpa [φ] using thickenedIndicator_le_one (hp n) K x
  have hlim : ∀ᵐ x ∂ν, Tendsto (fun n => φ n x) atTop (𝓝 0) := by
    have hstay : ∀ᵐ x ∂ν, x ∉ K := by
      simpa [ae_iff] using measure_mono_null hsub hzero
    have h := thickenedIndicator_tendsto_indicator_closure hp hv K
    rw [hK.closure_eq, tendsto_pi_nhds] at h
    filter_upwards [hstay] with x hx
    have t := NNReal.tendsto_coe.mpr (h x)
    simpa [φ, Set.indicator_of_notMem hx] using t
  have heq (n : ℕ) :
      ∑' i, (∫ x, φ n x * f i x ∂ν) = ∫ x, φ n x ∂μ := by
    have hs' : Summable (fun i => ‖∫ x, φ n x * f i x ∂ν‖) := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => ?_) hs
      apply norm_integral_le_of_norm_le (hf i).norm
      filter_upwards with x
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hb n x)
    exact ((hasSum_iff_tendsto_nat_of_summable_norm hs').mpr
      (hweak _ (hc n) (hb n))).tsum_eq
  have ht := series f hf hs φ hc hb hlim
  simp_rw [heq] at ht
  have hz : μ.real K = 0 :=
    tendsto_nhds_unique (tendsto_integral_thickenedIndicator_of_isClosed μ hK hp hv) ht
  rw [Measure.real_def, ENNReal.toReal_eq_zero_iff] at hz
  exact hz.elim hKpos.ne' (measure_ne_top μ K)

end SmoothDissonance.Reconstruction
