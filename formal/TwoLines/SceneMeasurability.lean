import TwoLines.BoxScene

/-!
# Borel measurability of the scenery path

The dyadic radius is approximated from above by a countable grid.
Right continuity in the radius keeps boundary atoms. This works at
every support point of an arbitrary finite measure.
-/

namespace TwoLines

noncomputable section

open Set MeasureTheory Filter Topology

namespace Tangent

scoped instance sceneSpace : MeasurableSpace (ProbabilityMeasure ↥box) :=
  borel (ProbabilityMeasure ↥box)

scoped instance sceneBorel : BorelSpace (ProbabilityMeasure ↥box) := ⟨rfl⟩

def gridRadius (n : ℕ) (r : ℝ) := (⌈r * (n + 1 : ℝ)⌉₊ : ℝ) / (n + 1 : ℝ)

theorem gridRadius_tendsto {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n => gridRadius n r) atTop (𝓝[≥] r) := by
  have hlo (n : ℕ) : r ≤ gridRadius n r :=
    (le_div_iff₀ (by positivity : 0 < (n + 1 : ℝ))).mpr (Nat.le_ceil _)
  have hhi (n : ℕ) : gridRadius n r ≤ r + 1 / (n + 1 : ℝ) := by
    rw [gridRadius, div_le_iff₀ (by positivity), add_mul,
      div_mul_cancel₀ _ (by positivity)]
    exact (Nat.ceil_lt_add_one (by positivity)).le
  have he : Tendsto (fun n : ℕ => r + 1 / (n + 1 : ℝ)) atTop (𝓝 r) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_add r
  exact tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he hlo hhi,
      Eventually.of_forall hlo⟩

end Tangent

open Tangent

theorem boxScenery_measurable {μ : Measure ℂ} [IsFiniteMeasure μ] {x : ℂ}
    (hx : x ∈ μ.support) : Measurable (boxScenery μ x) := by
  let g (r : ℝ) := inBox (rawScene μ x r).normalize
  apply measurable_of_tendsto_metrizable (f := fun n t => g (gridRadius n (dyadicRadius t)))
  · intro n
    exact (measurable_of_countable (fun k : ℕ => g ((k:ℝ) / (n + 1 : ℝ)))).comp
      ((dyadicRadius_continuous.measurable.mul measurable_const).nat_ceil)
  · apply tendsto_pi_nhds.mpr
    intro t
    have hr := dyadicRadius_pos t
    have h := (rawScene_right μ x hr).comp (gridRadius_tendsto hr)
    exact inBox_continuous.continuousAt.tendsto.comp
      (FiniteMeasure.tendsto_normalize_of_tendsto h (rawScene_ne_zero hx hr))

end
end TwoLines
