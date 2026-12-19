import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! Exact local dimensions add for independent finite products. This
checks the product step across resonance classes on actual measures.
It does not assert exact dimensionality of any projection or quotient. -/

noncomputable section
open MeasureTheory Metric Filter Topology Set Real

namespace ResonantClocks.ProductDimension

variable {I : Type*} [Fintype I] {X : I → Type*}
  [∀ i,MetricSpace (X i)] [∀ i,MeasurableSpace (X i)]

def slope {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] (ν : Measure Y) (x : Y) (r : ℝ) : ℝ :=
  log (ν.real (ball x r)) / log r

def exactLocal {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] (ν : Measure Y) (d : ℝ) : Prop :=
  ∀ᵐ x ∂ν, Tendsto (slope ν x) (𝓝[>] 0) (𝓝 d)

variable (μ : ∀ i, Measure (X i)) [∀ i, IsFiniteMeasure (μ i)]

private lemma log_sphere_product [∀ i, BorelSpace (X i)]
    (x : ∀ i, X i) (hx : ∀ i, x i ∈ (μ i).support) {r : ℝ} (hr : 0<r) :
    log ((Measure.pi μ).real (ball x r)) = ∑ i, log ((μ i).real (ball (x i) r)) := by
  simp only [measureReal_def,Measure.pi_ball μ x hr,ENNReal.toReal_prod]
  apply Real.log_prod
  intro i _
  exact (ENNReal.toReal_pos
    ((Measure.mem_support_iff_forall _).mp (hx i) _ (ball_mem_nhds _ hr)).ne'
    (measure_ne_top _ _)).ne'

/-- The finite product of exact-dimensional finite laws is exact dimensional
for the standard product metric, with dimension the sum of the dimensions. -/
theorem exact_local_pi [∀ i, BorelSpace (X i)] [∀ i, SecondCountableTopology (X i)]
    (d : I → ℝ) (h : ∀ i, exactLocal (μ i) (d i)) :
    exactLocal (Measure.pi μ) (∑ i,d i) := by
  have each : ∀ᵐ x : (∀ i, X i) ∂Measure.pi μ,
      ∀ i, Tendsto (slope (μ i) (x i)) (𝓝[>] 0) (𝓝 (d i)) ∧ x i ∈ (μ i).support := by
    rw [ae_all_iff]
    intro i
    exact (Measure.tendsto_eval_ae_ae (μ:=μ) (i:=i)).eventually
      ((h i).and (Measure.support_mem_ae (μ:=μ i)))
  filter_upwards [each] with x hx
  have H : Tendsto (fun r => ∑ i,slope (μ i) (x i) r) (𝓝[>] 0) (𝓝 (∑ i,d i)) :=
    tendsto_finset_sum _ (fun i _ => (hx i).1)
  apply H.congr'
  filter_upwards [(show ∀ᶠ r in 𝓝[>] (0:ℝ), 0<r from self_mem_nhdsWithin)] with r hr
  unfold slope
  rw [log_sphere_product μ x (fun i => (hx i).2) hr]
  simp only [div_eq_mul_inv,Finset.sum_mul]

end ResonantClocks.ProductDimension
