import AffineSingular
import CodedStationary
import CodedSeries

noncomputable section
namespace FlagRecovery.Barrier
open Finset

namespace Address

open MeasureTheory

variable {I E : Type*} [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ E]

def affine (A : I → E →ₗ[ℝ] E) (b : I → E) (i : I) (x : E) := A i x + b i

omit [MeasurableSpace I] [MeasurableSingletonClass I] [Fintype I]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem affine_dist {A : I → E →ₗ[ℝ] E} (b : I → E) {r : ℝ}
    (small : ∀ i x, ‖A i x‖ ≤ r * ‖x‖) (i : I) (x y : E) :
    dist (affine A b i x) (affine A b i y) ≤ r * dist x y := by
  rw [affine, affine, dist_add_right, dist_eq_norm, dist_eq_norm, ← map_sub]
  exact small i _

/-- From the infinite Bernoulli product and ordinary linear contraction
    to the stationarity equation, without a preassigned attractor. -/
theorem series_stationary (p : Measure I) [IsProbabilityMeasure p]
    {A : I → E →ₗ[ℝ] E} (b : I → E)
    {r : ℝ} (hr : 0 ≤ r) (hu : r < 1) (small : ∀ i x, ‖A i x‖ ≤ r * ‖x‖) :
    IsProbabilityMeasure ((iid p).map (coded (affine A b))) ∧
    ∀ L, MeasurableSet L →
      ((iid p).map (coded (affine A b))).real L =
        ∑ i, p.real {i} * ((iid p).map (coded (affine A b))).real (affine A b i ⁻¹' L) := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hf (i : I) : Continuous (affine A b i) :=
    (A i).continuous_of_finiteDimensional.add continuous_const
  have lip := affine_dist b small
  have hπ := measurable_coded hr hu lip hf
  exact ⟨Measure.isProbabilityMeasure_map hπ.aemeasurable,
    invariant p _ _ hπ (fun i => (hf i).measurable) (coding_rule hr hu lip hf)⟩

/-- The singularity part of Theorem 1.1 in full rank with a fixed invertible
    observation equal to the identity. All translations are allowed. -/
theorem singular_series (p : Measure I) [IsProbabilityMeasure p]
    (hp : ∀ i, 0 < p.real {i}) (A : I → E →ₗ[ℝ] E)
    {r : ℝ} (hr : 0 ≤ r) (hu : r < 1) (small : ∀ i x, ‖A i x‖ ≤ r * ‖x‖)
    (hd : ∀ i, (A i).det ≠ 0)
    (hc : ∑ i, p.real {i} * (Real.log |(A i).det| - Real.log (p.real {i})) = 0)
    (hn : ∃ i, |(A i).det| ≠ p.real {i})
    (ν : Measure E) [ν.IsAddHaarMeasure] (b : I → E) :
    (iid p).map (coded (affine A b)) ⟂ₘ ν := by
  obtain ⟨hprob,hi⟩ := series_stationary p b hr hu small
  exact Row.singular_affine hp (sum_weights p) A b hd hc hn hi

end Address
end FlagRecovery.Barrier
