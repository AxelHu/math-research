import EntropySlopes.Gaussian.Sampling
import EntropySlopes.Riesz

/-!
# Unconditional noise data, endpoint sum and Riesz energy in dimension one

No Fisher-information hypothesis remains. The only geometric input for
the endpoint theorem is the upper dyadic mass estimate on the observation.
-/

open Real Finset Filter EntropyIncrements
open scoped Topology
noncomputable section

namespace EntropySlopes.Gaussian

open MeasureTheory
open scoped ENNReal

theorem line_data : HasNoiseData 1 12 := by
  intro n D hD
  refine ⟨Pair.curve (Line.data n hD), Line.deficit n hD, ?_⟩
  intro m _
  simpa using Line.sampling_error n hD m

theorem line_gap {s : ℝ} (_hs : 0 < s) (_hu : s < 1) :
    Gap s (min s (1-s)) := by
  intro k
  rcases le_or_gt k 0 with hk | hk
  · have h : (k:ℝ) ≤ 0 := by exact_mod_cast hk
    exact (min_le_left _ _).trans (by linarith [neg_le_abs ((k : ℝ)-s)])
  · have h : (1:ℝ) ≤ k := by exact_mod_cast (show (1:ℤ) ≤ k by omega)
    exact (min_le_right _ _).trans (by linarith [le_abs_self ((k : ℝ)-s)])

end EntropySlopes.Gaussian

namespace EntropySlopes.Observation
open MeasureTheory Gaussian
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {s C : ℝ}
    (X : Observation Ω 1) (μ : Measure Ω) [IsFiniteMeasure μ]

theorem line_endpoint (hs : 0 < s) (hu : s < 1)
    (hC : 0 < C) (hf : X.Frostman μ s C) :
    Summable (X.additive μ s C) ∧
      min s (1-s) * (∑' n, X.additive μ s C n) ≤
        1332 * μ.real Set.univ ^ 3 * (budget 1 (12+9000))^2 :=
  X.endpoint μ line_data hC hf (lt_min hs (sub_pos.mpr hu))
    ((min_le_left s (1-s)).trans hu.le) (line_gap hs hu)

theorem line_riesz (hs : 0 < s) (hu : s < 1)
    (hC : 0 < C) (hf : X.Frostman μ s C) :
    (∫⁻ p, ENNReal.ofReal (X.radius p)^(-s) ∂(μ.prod μ).prod (μ.prod μ)) < ⊤ :=
  X.riesz μ line_data hs hC hf (lt_min hs (sub_pos.mpr hu))
    ((min_le_left s (1-s)).trans hu.le) (line_gap hs hu)

end EntropySlopes.Observation
