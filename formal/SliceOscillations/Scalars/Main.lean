import SliceOscillations.Scalars.Mixtures
import SliceOscillations.Scalars.Inclusion

/-! Stationary and ergodic probabilities for one observation. All
quantifiers over tests, laws and scalars follow the choice of observation. -/

noncomputable section
set_option maxHeartbeats 420000
set_option maxRecDepth 4096
namespace SliceOscillations.Scalars.Main

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Paths Tracks Stationary Proportions Scales Visits.LocalControl

variable {x : Torus} {y : ℝ}

theorem common (h : Paths.Main.Good x y) :
    IsCompact (allowed (Order.actual x y)) ∧
    0 ∈ allowed (Order.actual x y) ∧ 1 ∈ allowed (Order.actual x y) ∧
    Supports.universal ⊆ allowed (Order.actual x y) ∧
    ∀ᵐ z ∂Stationary.base, ∀ c ∈ allowed (Order.actual x y), draw c z ∈ Order.actual x y :=
  ⟨Scales.compact (Tracks.closed _ _),(endpoints h).1,(endpoints h).2,Supports.contained h,
    Scales.all_angles (Tracks.closed _ _)⟩

theorem stationary (h : Admissible (e x) y) {μ : Measure Space} [IsProbabilityMeasure μ]
    (a : On (Order.actual x y) μ) :
    (∀ᵐ p ∂μ, ratio p ∈ Icc (0:ℝ) 1 ∧ draw (ratio p) p.1 = p ∧
      ∀ i : ℕ, ratio (move i p) = ratio p) ∧
    μ.map Independence.pair = (μ.map ratio).prod Stationary.base ∧
    (∀ᵐ c ∂μ.map ratio, c ∈ allowed (Order.actual x y)) ∧
    Mixtures.law (μ.map ratio) = μ :=
  ⟨Proportions.law h a,Independence.joint h a,Mixtures.ranges h a,Mixtures.mixture h a⟩

theorem inverse (x : Torus) (y : ℝ) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (a : ∀ᵐ c ∂ν, c ∈ allowed (Order.actual x y)) :
    IsProbabilityMeasure (Mixtures.law ν) ∧ On (Order.actual x y) (Mixtures.law ν) ∧
      (Mixtures.law ν).map ratio = ν :=
  ⟨Mixtures.probability,Mixtures.on_hull (Tracks.closed _ _) a,Mixtures.recovered⟩

theorem ergodic (h : Admissible (e x) y) {μ : Measure Space} [IsProbabilityMeasure μ] :
    On (Order.actual x y) μ ∧ Ergodic (move 1) μ ↔
      ∃! c, c ∈ allowed (Order.actual x y) ∧ Extreme.fibre c = μ := by
  refine ⟨fun a => (Extreme.classification h a.1).mp a.2,?_⟩
  rintro ⟨c,⟨m,rfl⟩,_⟩
  exact ⟨Extreme.on_hull (Tracks.closed _ _) m,Extreme.ergodic c⟩

theorem all : ∀ᵐ θ : ℝ, ∀ᵐ y ∂volume.restrict (N (Circle.exp θ)),
    let X := Order.actual (θ : Torus) y
    IsCompact (allowed X) ∧ 0 ∈ allowed X ∧ 1 ∈ allowed X ∧
    (∀ μ : Measure Space, IsProbabilityMeasure μ → On X μ →
      ∃! ν : Measure ℝ, IsProbabilityMeasure ν ∧ (∀ᵐ c ∂ν, c ∈ allowed X) ∧ Mixtures.law ν = μ) ∧
    ∀ μ : Measure Space, IsProbabilityMeasure μ →
      (On X μ ∧ Ergodic (move 1) μ ↔ ∃! c, c ∈ allowed X ∧ Extreme.fibre c = μ) := by
  filter_upwards [Paths.Main.typical] with θ a
  filter_upwards [a] with y h
  obtain ⟨u,v,w,_⟩ := common h
  exact ⟨u,v,w,fun _ _ => Mixtures.unique h.1,fun _ _ => ergodic h.1⟩

end SliceOscillations.Scalars.Main
