import SliceOscillations.Paths.Backward
import SliceOscillations.Paths.Separation
import SliceOscillations.Paths.Strictness
import SliceOscillations.Paths.Factor

/-! The compact invariant hull, its extremal laws and the common angular
factor are obtained for the same set of typical slice observations. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Paths.Main

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Tracks Distribution Visits.LocalControl Stationary

def Good (x : Torus) (y : ℝ) : Prop :=
  Admissible (e x) y ∧ WindowLaw.Law (e x) (CountLaw.sample (e x) y)

theorem typical : ∀ᵐ θ : ℝ, ∀ᵐ y ∂volume.restrict (N (Circle.exp θ)), Good (θ : Torus) y := by
  filter_upwards [Visits.Main.all] with θ h
  filter_upwards [h] with y u
  rw [Good,Transfer.Reflection.coe]
  exact ⟨u.1,u.2.fixed⟩

variable {x : Torus} {y : ℝ}

theorem angular (h : Good x y) :
    ∀ᵐ z : Torus, Tracks.graph z ∈ Order.actual x y ∧
      Tracks.graph z ≠ Tracks.zero z ∧ Fibres.Proximal (Tracks.graph z) (Tracks.zero z) ∧
      liminf (Tracks.graph z).2 atTop = 0 ∧
      limsup (Tracks.graph z).2 atTop = Statistics.topLength ∧
      Tendsto (Averages.Maximal.avg (Tracks.graph z).2) atTop (𝓝 (Angles.value id)) := by
  filter_upwards [Minimal.double h.2,Separation.maximum,Separation.average] with z u b t
  have a := Order.under h.1 u.1
  have d := Order.under h.1 (Minimal.zero_inside h.1 h.2 (mem_range_self z))
  exact ⟨u.1,u.2,(Fibres.iff a d).mpr rfl,Separation.vanishes a,b,t⟩

theorem measures (h : Good x y) {μ : Measure Space} [IsProbabilityMeasure μ]
    (m : On (Order.actual x y) μ) :
    μ.map Prod.fst = Stationary.base ∧ range Tracks.zero ⊆ μ.support ∧
      Score.score μ ∈ Icc 0 (Angles.value id) ∧
      (Score.score μ = 0 ↔ μ = lower) ∧
      (Score.score μ = Angles.value id ↔ μ = upper) :=
  ⟨Marginal.angular m.1,Support.all h.1 m,Score.range h.1 m,
    Unique.minimum h.1 m,Unique.maximum h.1 m⟩

theorem order (h : Good x y) {μ : Measure Space} [IsProbabilityMeasure μ]
    (m : On (Order.actual x y) μ) {F : Space → ℝ} (mf : Measurable F)
    (b : Comparison.Increasing F) (l : Integrable F lower) (a : Integrable F upper) :
    Integrable F μ ∧ (∫ p, F p ∂μ) ∈ Icc (∫ p, F p ∂lower) (∫ p, F p ∂upper) ∧
      ∀ k : ℕ, Comparison.Strict F k →
      ((∫ p, F p ∂μ) = (∫ p, F p ∂lower) ↔ μ = lower) ∧
      ((∫ p, F p ∂μ) = (∫ p, F p ∂upper) ↔ μ = upper) := by
  obtain ⟨i,r⟩ := Comparison.range h.1 m mf b l a
  exact ⟨i,r,fun _ t => ⟨Strictness.minimum h.1 m mf b l a t,
    Strictness.maximum h.1 m mf b l a t⟩⟩

end SliceOscillations.Paths.Main
