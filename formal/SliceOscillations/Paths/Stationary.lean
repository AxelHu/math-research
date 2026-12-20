import SliceOscillations.Paths.Tracks
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-! Stationary lifts of normalized angular measure. Both graph maps
intertwine the angular rotation and the record shift. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Paths.Stationary

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Tracks Distribution

def base : Measure Torus := ((volume : Measure Torus) univ)⁻¹ • volume

instance probability : IsProbabilityMeasure base := by
  constructor
  rw [base,Measure.smul_apply,smul_eq_mul]
  exact ENNReal.inv_mul_cancel (measure_univ_ne_zero.mpr (NeZero.ne _)) (measure_ne_top _ _)

theorem mean (g : Torus → ℝ) :
    ∫ x, g x ∂base = ErgodicMean.mean volume g := by
  rw [base,integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul,inv_mul_eq_div]
  rfl

theorem lift_ae {P : Torus → Prop} (h : ∀ᵐ x ∂volume, P x) : ∀ᵐ x ∂base, P x :=
  ae_smul_measure h _

theorem rotates (n : ℕ) : base.map (turn n) = base := by
  have h : MeasurePreserving (turn n) volume volume :=
    measurePreserving_add_right volume (n • Rotation.shift)
  rw [base,Measure.map_smul,h.map_eq]

def Fixed (μ : Measure Space) : Prop :=
  MeasurePreserving (move 1) μ μ

def On (X : Set Space) (μ : Measure Space) : Prop :=
  Fixed μ ∧ ∀ᵐ p ∂μ, p ∈ X

theorem compose {F : Torus → Space} (m : Measurable F)
    (t : ∀ z n, move n (F z) = F (turn n z)) : Fixed (base.map F) := by
  refine ⟨(continuous_move 1).measurable,?_⟩
  rw [Measure.map_map (continuous_move 1).measurable m]
  have eq : move 1 ∘ F = F ∘ turn 1 := funext fun z => t z 1
  rw [eq,← Measure.map_map m (continuous_turn 1).measurable,rotates]

def upper : Measure Space := base.map Tracks.graph

def lower : Measure Space := base.map Tracks.zero

instance upper_prob : IsProbabilityMeasure upper :=
  isProbabilityMeasure_map measurable_graph.aemeasurable

instance lower_prob : IsProbabilityMeasure lower :=
  isProbabilityMeasure_map continuous_zero.measurable.aemeasurable

theorem upper_fixed : Fixed upper := compose measurable_graph move_graph

theorem lower_fixed : Fixed lower := compose continuous_zero.measurable move_zero

variable {μ : Measure Space}

theorem step (h : Fixed μ) (n : ℕ) : MeasurePreserving (move n) μ μ := by
  induction n with
  | zero =>
    have i : move 0 = id := by
      funext p
      simp only [move,turn,zero_smul,add_zero,zero_add,Prod.mk.eta,id_eq]
    rw [i]
    exact MeasurePreserving.id μ
  | succ n ih =>
    have e : move (n+1) = move 1 ∘ move n := funext fun p => (move_add p n 1).symm
    rw [e]
    exact MeasurePreserving.comp h ih

theorem invariant (h : Fixed μ) (n : ℕ) {f : Space → ℝ} (m : Measurable f) :
    (∫ p, f (move n p) ∂μ) = ∫ p, f p ∂μ := by
  have u := step h n
  rw [← integral_map u.measurable.aemeasurable m.aestronglyMeasurable,u.map_eq]

end SliceOscillations.Paths.Stationary
