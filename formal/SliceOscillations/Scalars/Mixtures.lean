import SliceOscillations.Scalars.Independence
import SliceOscillations.Scalars.Scales

/-! The distribution of the scale parametrizes stationary probabilities
bijectively. Sampling the scale and an independent uniform phase gives the inverse. -/

noncomputable section
set_option maxHeartbeats 420000
set_option maxRecDepth 4096
namespace SliceOscillations.Scalars.Mixtures

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Paths Tracks Stationary Proportions Scales Independence Visits.LocalControl

def law (ν : Measure ℝ) := (ν.prod Stationary.base).map plot

variable {ν : Measure ℝ} [IsProbabilityMeasure ν]

instance probability : IsProbabilityMeasure (law ν) :=
  isProbabilityMeasure_map measurable_plot.aemeasurable

theorem fixed : Fixed (law ν) := by
  have a : MeasurePreserving (turn 1) Stationary.base Stationary.base :=
    ⟨(continuous_turn _).measurable,rotates 1⟩
  have b := (MeasurePreserving.id ν).prod a
  have g : MeasurePreserving plot (ν.prod Stationary.base) (law ν) := ⟨measurable_plot,rfl⟩
  exact g.of_semiconj b (fun z => (move_draw z.1 z.2 1).symm) (continuous_move 1).measurable

theorem on_hull {X : Set Space} (c : IsClosed X) (a : ∀ᵐ r ∂ν, r ∈ allowed X) :
    On X (law ν) := by
  refine ⟨fixed,?_⟩
  have m : MeasurableSet {p | plot p ∈ X} := measurable_plot c.measurableSet
  apply (ae_map_iff measurable_plot.aemeasurable c.measurableSet).mpr
  exact (Measure.ae_prod_iff_ae_ae m).mpr (a.mono fun _ h => h.2)

omit [IsProbabilityMeasure ν] in
theorem recovered : (law ν).map ratio = ν := by
  rw [law,Measure.map_map measurable_ratio measurable_plot]
  have e : ratio ∘ plot =ᵐ[ν.prod Stationary.base] Prod.fst := by
    have m := measurableSet_eq_fun (measurable_ratio.comp measurable_plot) measurable_fst
    refine (Measure.ae_prod_iff_ae_ae m).mpr (ae_of_all _ fun c => ?_)
    filter_upwards [Stationary.lift_ae Distribution.LengthLaw.pos] with x p
    exact Proportions.read p c
  rw [Measure.map_congr e]
  ext S m
  rw [Measure.map_apply measurable_fst m]
  have n : (Prod.fst ⁻¹' S : Set (ℝ × Torus)) = S ×ˢ univ := by ext z; simp
  rw [n,Measure.prod_prod,measure_univ,mul_one]

variable {x : Torus} {y : ℝ} {μ : Measure Space} [IsProbabilityMeasure μ]

theorem mixture (h : Admissible (e x) y) (a : On (Order.actual x y) μ) :
    law (μ.map ratio) = μ := by
  rw [law,← joint h a,Measure.map_map measurable_plot measurable_pair]
  refine (Measure.map_congr ?_).trans Measure.map_id
  exact (Proportions.law h a).mono fun _ b => b.2.1

theorem ranges (h : Admissible (e x) y) (a : On (Order.actual x y) μ) :
    ∀ᵐ c ∂μ.map ratio, c ∈ allowed (Order.actual x y) := by
  have c : IsClosed (Order.actual x y) := Tracks.closed _ _
  have r : ∀ᵐ t ∂μ.map ratio, t ∈ Icc (0:ℝ) 1 :=
    (ae_map_iff measurable_ratio.aemeasurable measurableSet_Icc).mpr
      ((Proportions.law h a).mono fun _ g => g.1)
  have m : ∀ᵐ p ∂law (μ.map ratio), p ∈ Order.actual x y := by
    rw [mixture h a]
    exact a.2
  have b := ae_of_ae_map measurable_plot.aemeasurable m
  filter_upwards [r,Measure.ae_ae_of_ae_prod b] with t ht ht' using ⟨ht,ht'⟩

theorem unique (h : Admissible (e x) y) (a : On (Order.actual x y) μ) :
    ∃! ξ : Measure ℝ, IsProbabilityMeasure ξ ∧
      (∀ᵐ c ∂ξ, c ∈ allowed (Order.actual x y)) ∧ law ξ = μ := by
  refine ⟨μ.map ratio,⟨isProbabilityMeasure_map measurable_ratio.aemeasurable,
    ranges h a,mixture h a⟩,?_⟩
  rintro ξ ⟨_,_,e⟩
  rw [← e,recovered]

end SliceOscillations.Scalars.Mixtures
