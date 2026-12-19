import DiagonalDimension.Hausdorff
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Topology.MetricSpace.Pseudo.Pi

/-! With the sup metric, product balls are genuine Cartesian products at each positive radius. Exact-dimensional scalar laws therefore give full-measure product supports of the summed dimension, including for the empty coordinate family. -/
noncomputable section
namespace MultiplicativeConvolutions.ProductExactSupports
open Set MeasureTheory Filter Topology Metric
open DiagonalDimension
open scoped ENNReal
variable {I : Type*} [Fintype I]
theorem product_local (μ : I→Measure ℝ) [∀ i,IsProbabilityMeasure (μ i)] (d : I→ℝ)
    (h : ∀ i,∀ᵐ x ∂μ i,Tendsto (localSlope (μ i) x) (𝓝[>] 0) (𝓝 (d i))) :
    ∀ᵐ x ∂Measure.pi μ,Tendsto (localSlope (Measure.pi μ) x) (𝓝[>] 0) (𝓝 (∑ i,d i)):=by
  have hh := ae_all_iff.mpr (fun i=>(Measure.quasiMeasurePreserving_eval μ i).ae ((h i).and (Measure.support_mem_ae (μ:=μ i))))
  filter_upwards [hh] with x hx
  have ht:=tendsto_finset_sum Finset.univ (fun i _=>(hx i).1)
  apply ht.congr'
  filter_upwards [small_radii] with r hr
  unfold localSlope
  rw [Measure.real,ball_pi x hr.1,Measure.pi_pi,ENNReal.toReal_prod]
  change (∑ i,Real.log ((μ i).real (ball (x i) r))/Real.log r)=Real.log (∏ i,(μ i).real (ball (x i) r))/Real.log r
  rw [Real.log_prod (s:=Finset.univ) (fun i _=>(real_ball_pos (ν:=μ i) (hx i).2 hr.1).ne')]
  exact (Finset.sum_div ..).symm
theorem full_product_support (μ : I→Measure ℝ) [∀ i,IsProbabilityMeasure (μ i)] (d : I→ℝ)
    (h : ∀ i,∀ᵐ x ∂μ i,Tendsto (localSlope (μ i) x) (𝓝[>] 0) (𝓝 (d i))) :
    ∃ T : Set (I→ℝ),MeasurableSet T ∧ (Measure.pi μ) Tᶜ=0 ∧ dimH T=ENNReal.ofReal (∑ i,d i):=
  (hausdorff_of_local (Measure.pi μ) (product_local μ d h)).2
end MultiplicativeConvolutions.ProductExactSupports
