import SliceOscillations.Paths.Support
import SliceOscillations.Paths.Marginal

/-! The average current count has two sharp endpoints. At either endpoint
its pointwise upper or lower bound is attained almost everywhere. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Paths.Score

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Tracks Distribution Stationary Visits.LocalControl

def value (p : Space) := p.2 0

def roof (p : Space) := Angles.phase p.1

def score (μ : Measure Space) := ∫ p, value p ∂μ

theorem value_meas : Measurable value :=
  (measurable_pi_apply 0).comp measurable_snd

theorem roof_meas : Measurable roof := Angles.phase_meas.comp measurable_fst

theorem upper_value : score upper = Angles.value id := by
  rw [score,upper,integral_map measurable_graph.aemeasurable
    value_meas.aestronglyMeasurable,Stationary.mean]
  simp only [value,Tracks.graph,turn,zero_smul,add_zero]
  rfl

theorem lower_value : score lower = 0 := by
  rw [score,lower,integral_map continuous_zero.measurable.aemeasurable
    value_meas.aestronglyMeasurable]
  exact integral_zero _ _

variable {x : Torus} {y : ℝ} {μ : Measure Space} [IsProbabilityMeasure μ]

theorem roof_mean (h : Fixed μ) : (∫ p, roof p ∂μ) = Angles.value id := by
  unfold roof
  rw [← integral_map measurable_fst.aemeasurable Angles.phase_meas.aestronglyMeasurable,
    Marginal.angular h,Stationary.mean]
  rfl

theorem roof_int : Integrable roof μ := by
  refine (integrable_const (25:ℝ)).mono' roof_meas.aestronglyMeasurable ?_
  filter_upwards with p
  rw [Real.norm_of_nonneg (show 0 ≤ roof p from Statistics.nonneg _)]
  exact (Angles.bound _).2

omit [IsProbabilityMeasure μ] in
theorem point (h : Admissible (e x) y) (u : On (Order.actual x y) μ) :
    ∀ᵐ p ∂μ, 0 ≤ value p ∧ value p ≤ roof p :=
  u.2.mono fun _ m => Order.current h m

theorem value_int (h : Admissible (e x) y) (u : On (Order.actual x y) μ) :
    Integrable value μ := by
  refine (integrable_const (25:ℝ)).mono' value_meas.aestronglyMeasurable ?_
  filter_upwards [point h u] with p q
  rw [Real.norm_of_nonneg q.1]
  exact q.2.trans (Angles.bound _).2

theorem range (h : Admissible (e x) y) (u : On (Order.actual x y) μ) :
    score μ ∈ Icc 0 (Angles.value id) := by
  refine ⟨integral_nonneg_of_ae ((point h u).mono fun _ g => g.1),?_⟩
  rw [← roof_mean u.1]
  exact integral_mono_ae (value_int h u) roof_int ((point h u).mono fun _ g => g.2)

theorem low (h : Admissible (e x) y) (u : On (Order.actual x y) μ) (a : score μ = 0) :
    ∀ᵐ p ∂μ, value p = 0 :=
  (integral_eq_zero_iff_of_nonneg_ae ((point h u).mono fun _ g => g.1)
    (value_int h u)).mp a

theorem high (h : Admissible (e x) y) (u : On (Order.actual x y) μ)
    (a : score μ = Angles.value id) : ∀ᵐ p ∂μ, value p = roof p := by
  have z : (∫ p, (roof-value) p ∂μ) = 0 := by
    rw [integral_sub' roof_int (value_int h u),roof_mean u.1,← a]
    exact sub_self _
  have b : 0 ≤ᵐ[μ] (roof-value) :=
    (point h u).mono fun _ g => sub_nonneg.mpr g.2
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae b
    (roof_int.sub (value_int h u))).mp z] with p w
  exact (sub_eq_zero.mp w).symm

end SliceOscillations.Paths.Score
