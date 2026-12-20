import SliceOscillations.Weyl.Clipping

/-! A stationary average is an integral over scale of the angular profile.
The phase profile can be discontinuous, yet this scalar profile is continuous. -/

noncomputable section
set_option maxHeartbeats 420000
set_option maxRecDepth 4096
namespace SliceOscillations.Weyl.Profile

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Paths Tracks Stationary Scalars Proportions Scales Visits.LocalControl

def value (F : Space → ℝ) (c : ℝ) := ∫ z, F (draw c z) ∂Stationary.base

variable {X : Set Space} {F : Space → ℝ} {μ : Measure Space} {x : Torus} {y : ℝ}

theorem continuous (k : IsCompact X) (h : Continuous F) :
    ContinuousOn (value F) (allowed X) := by
  obtain ⟨C,b⟩ := k.exists_bound_of_continuousOn h.continuousOn
  refine continuousOn_of_dominated (bound := fun _ => C)
    (F := fun c z => F (draw c z)) (fun c _ => ?_) (fun c m => ?_)
    (integrable_const _) (ae_of_all _ fun z => ?_)
  · exact (h.measurable.comp (measurable_draw c)).aestronglyMeasurable
  · exact m.2.mono fun z a => b _ a
  exact (h.comp (continuous_draw z)).continuousOn

theorem fibre (h : Continuous F) (c : ℝ) :
    (∫ p, F p ∂Extreme.fibre c) = value F c :=
  integral_map (measurable_draw c).aemeasurable h.measurable.aestronglyMeasurable

theorem average [IsProbabilityMeasure μ] (a : Admissible (e x) y)
    (m : On (Order.actual x y) μ) (h : Continuous F) (i : Integrable F μ) :
    Integrable (value F) (μ.map ratio) ∧
    (∫ q, F q ∂μ) = ∫ c, value F c ∂μ.map ratio := by
  let ν := μ.map ratio
  haveI : IsProbabilityMeasure ν := isProbabilityMeasure_map measurable_ratio.aemeasurable
  have e : Mixtures.law ν = μ := Mixtures.mixture a m
  have j : Integrable F ((ν.prod Stationary.base).map plot) := by
    change Integrable F (Mixtures.law ν)
    rw [e]
    exact i
  have b := j.comp_measurable measurable_plot
  refine ⟨b.integral_prod_left,?_⟩
  calc
    _ = ∫ p, F p ∂(ν.prod Stationary.base).map plot := by rw [show
      (ν.prod Stationary.base).map plot = μ from e]
    _ = ∫ q, (F ∘ plot) q ∂ν.prod Stationary.base :=
      integral_map measurable_plot.aemeasurable h.measurable.aestronglyMeasurable
    _ = _ := integral_prod _ b

theorem bounds [IsProbabilityMeasure μ] (a : Admissible (e x) y)
    (m : On (Order.actual x y) μ) (h : Continuous F) (i : Integrable F μ)
    {u v : ℝ} (r : ∀ c ∈ allowed (Order.actual x y), value F c ∈ Icc u v) :
    (∫ q, F q ∂μ) ∈ Icc u v := by
  haveI : IsProbabilityMeasure (μ.map ratio) := isProbabilityMeasure_map measurable_ratio.aemeasurable
  obtain ⟨j,t⟩ := average a m h i
  rw [t]
  have l := Mixtures.ranges a m
  constructor
  · simpa only [integral_const,probReal_univ,one_smul] using
      integral_mono_ae (integrable_const u) j (l.mono fun c b => (r c b).1)
  simpa only [integral_const,probReal_univ,one_smul] using
    integral_mono_ae j (integrable_const v) (l.mono fun c b => (r c b).2)

end SliceOscillations.Weyl.Profile
