import SliceOscillations.Paths.Score

/-! Equality at the current coordinate forces equality at all coordinates.
Uniformity of the angular marginal then identifies the stationary law. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Paths.Unique

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Tracks Distribution Stationary Visits.LocalControl

variable {x : Torus} {y : ℝ} {μ : Measure Space} [IsProbabilityMeasure μ]

theorem determined (h : Fixed μ) {g : Torus → Space} (m : Measurable g)
    (w : ∀ᵐ p ∂μ, g p.1 = p) : μ = Stationary.base.map g := by
  rw [← Marginal.angular h,Measure.map_map m measurable_fst]
  exact Measure.map_id.symm.trans (Measure.map_congr (w.mono fun _ a => a.symm))

omit [IsProbabilityMeasure μ] in
theorem spread (h : Fixed μ) {P : Space → Prop} (w : ∀ᵐ p ∂μ, P p) :
    ∀ᵐ p ∂μ, ∀ i : ℕ, P (move i p) :=
  ae_all_iff.mpr fun i => (Stationary.step h i).quasiMeasurePreserving.ae w

theorem minimum (h : Admissible (e x) y) (u : On (Order.actual x y) μ) :
    Score.score μ = 0 ↔ μ = lower := by
  refine ⟨fun a => ?_,fun t => t.symm ▸ Score.lower_value⟩
  apply determined u.1 Tracks.continuous_zero.measurable
  filter_upwards [spread u.1 (Score.low h u a)] with p g
  exact Prod.ext rfl (funext fun i => (g i).symm)

theorem maximum (h : Admissible (e x) y) (u : On (Order.actual x y) μ) :
    Score.score μ = Angles.value id ↔ μ = upper := by
  refine ⟨fun a => ?_,fun t => t.symm ▸ Score.upper_value⟩
  apply determined u.1 measurable_graph
  filter_upwards [spread u.1 (Score.high h u a)] with p g
  exact Prod.ext rfl (funext fun i => (g i).symm)

theorem distinct : upper ≠ lower := by
  intro h
  have a := Score.upper_value
  rw [h,Score.lower_value] at a
  exact Statistics.pos.ne a

end SliceOscillations.Paths.Unique
