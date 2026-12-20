import SliceOscillations.Scalars

/-! The phase is a coordinate of each limiting record. All counts are
by address, even when two projected cylinders coincide. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Scalars.Statement

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

abbrev Space := Torus × (ℕ → ℝ)

def a (x : Torus) (y : ℝ) (n : ℕ) :=
  (125/169:ℝ)^n * GPBranchCount.count (e x) y univ n /
    ((sigma (e x)).rnDeriv volume y).toReal

def turn (n : ℕ) (x : Torus) := x + n • Rotation.shift

def advance (n : ℕ) (p : Space) : Space := (turn n p.1,fun j => p.2 (n+j))

def X (x : Torus) (y : ℝ) : Set Space :=
  {p | ∃ s : ℕ → ℕ, Tendsto s atTop atTop ∧
    Tendsto (fun j => advance (s j) (x,a x y)) atTop (𝓝 p)}

def l (z : Torus) := volume.real (N (e z))

def bar := (∫ z, l z) / (volume : Measure Torus).real univ

def angular (z : Torus) : Space := (z,fun i => l (turn i z))

def base : Measure Torus := ((volume : Measure Torus) univ)⁻¹ • volume

def high : Measure Space := base.map angular


def carried (K : Set Space) (μ : Measure Space) : Prop :=
  MeasurePreserving (advance 1) μ μ ∧ ∀ᵐ p ∂μ, p ∈ K

def ratio (p : Space) := p.2 0 / l p.1

def graphAt (c : ℝ) (x : Torus) : Space := (x,fun i => c * l (turn i x))

def graphLaw (c : ℝ) := base.map (graphAt c)

def mix (ν : Measure ℝ) := (ν.prod base).map (fun z => graphAt z.1 z.2)

def permitted (K : Set Space) :=
  {c : ℝ | c ∈ Icc (0:ℝ) 1 ∧ ∀ᵐ x ∂base, graphAt c x ∈ K}

def D := permitted high.support

def scale (c : ℝ) (p : Space) : Space := (p.1,fun i => c * p.2 i)

theorem hull (x : Torus) (y : ℝ) : X x y = Paths.Order.actual x y := by
  ext p
  exact ⟨fun ⟨_,h,c⟩ => Paths.Limits.enters h c,fun m => Paths.Limits.extract m⟩

theorem scales : ∀ᵐ θ : ℝ, ∀ᵐ y ∂volume.restrict (N (Circle.exp θ)),
    let K := X (θ : Torus) y
    IsCompact (permitted K) ∧ 0 ∈ permitted K ∧ 1 ∈ permitted K ∧
      D ⊆ permitted K ∧ ∀ᵐ z ∂base, ∀ c ∈ permitted K, graphAt c z ∈ K := by
  filter_upwards [Paths.Main.typical] with θ a
  filter_upwards [a] with y h
  rw [hull]
  exact Main.common h

theorem proportional : ∀ᵐ θ : ℝ, ∀ᵐ y ∂volume.restrict (N (Circle.exp θ)),
    let K := X (θ : Torus) y
    ∀ μ : Measure Space, IsProbabilityMeasure μ → carried K μ →
      (∀ᵐ p ∂μ, ratio p ∈ Icc (0:ℝ) 1 ∧ graphAt (ratio p) p.1 = p ∧
        ∀ i : ℕ, ratio (advance i p) = ratio p) ∧
      μ.map (fun p => (ratio p,p.1)) = (μ.map ratio).prod base ∧
      (∀ᵐ c ∂μ.map ratio, c ∈ permitted K) ∧ mix (μ.map ratio) = μ := by
  filter_upwards [Paths.Main.typical] with θ a
  filter_upwards [a] with y h
  rw [hull]
  exact fun _ _ t => Main.stationary h.1 t

theorem mixtures : ∀ᵐ θ : ℝ, ∀ᵐ y ∂volume.restrict (N (Circle.exp θ)),
    let K := X (θ : Torus) y
    ∀ μ : Measure Space, IsProbabilityMeasure μ → carried K μ →
      ∃! ν : Measure ℝ, IsProbabilityMeasure ν ∧ (∀ᵐ c ∂ν, c ∈ permitted K) ∧ mix ν = μ := by
  filter_upwards [Paths.Main.typical] with θ a
  filter_upwards [a] with y h
  rw [hull]
  exact fun _ _ t => Mixtures.unique h.1 t

theorem realization (x : Torus) (y : ℝ) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (a : ∀ᵐ c ∂ν, c ∈ permitted (X x y)) :
    IsProbabilityMeasure (mix ν) ∧ carried (X x y) (mix ν) ∧ (mix ν).map ratio = ν := by
  rw [hull] at a ⊢
  exact Main.inverse x y a

theorem ergodic : ∀ᵐ θ : ℝ, ∀ᵐ y ∂volume.restrict (N (Circle.exp θ)),
    let K := X (θ : Torus) y
    ∀ μ : Measure Space, IsProbabilityMeasure μ →
      (carried K μ ∧ Ergodic (advance 1) μ ↔ ∃! c, c ∈ permitted K ∧ graphLaw c = μ) := by
  filter_upwards [Paths.Main.typical] with θ a
  filter_upwards [a] with y h
  rw [hull]
  exact fun _ _ => Main.ergodic h.1

theorem components (c : ℝ) :
    IsProbabilityMeasure (graphLaw c) ∧ Ergodic (advance 1) (graphLaw c) ∧
      (∀ᵐ p ∂graphLaw c, ratio p = c) ∧ (∫ p, p.2 0 ∂graphLaw c) = c * bar :=
  ⟨Extreme.probability _,Extreme.ergodic _,Extreme.scale _,Geometry.score _⟩

theorem singular {c d : ℝ} (n : c ≠ d) : graphLaw c ⟂ₘ graphLaw d :=
  Geometry.singular n

theorem action {K : Set Space} (h : IsClosed K) {c d : ℝ}
    (a : c ∈ permitted K) (b : d ∈ D) : c * d ∈ permitted K :=
  Supports.multiply h a b

theorem geometry : ∀ᵐ θ : ℝ, ∀ᵐ y ∂volume.restrict (N (Circle.exp θ)),
    let K := X (θ : Torus) y
    IsCompact D ∧ 0 ∈ D ∧ 1 ∈ D ∧
    (∀ c : ℝ, (graphLaw c).support = scale c '' high.support) ∧
    (∀ c : ℝ, c ∈ permitted K ↔ c ∈ Icc (0:ℝ) 1 ∧ MapsTo (scale c) high.support K) ∧
    ∀ a b : ℝ, 0 ≤ a → 0 < b →
      ((graphLaw a).support ⊆ (graphLaw b).support ↔ a/b ∈ D) := by
  filter_upwards [Paths.Main.typical] with θ a
  filter_upwards [a] with y h
  rw [hull]
  exact ⟨Supports.compact,Supports.zero h,Supports.one,Geometry.exact_support h,
    fun _ => Supports.criterion (Paths.Tracks.closed _ _),fun _ _ => Inclusion.order h⟩

theorem chain : ∀ᵐ θ : ℝ, ∀ᵐ y ∂volume.restrict (N (Circle.exp θ)),
    let K := X (θ : Torus) y
    ∀ c ∈ D, 0 < c → c < 1 → ∀ n : ℕ, c^n ∈ permitted K ∧
      (graphLaw (c^(n+1))).support ⊂ (graphLaw (c^n)).support := by
  filter_upwards [Paths.Main.typical] with θ a
  filter_upwards [a] with y h
  rw [hull]
  exact fun c m p q n => ⟨Supports.contained h (Gap.powers m n),Inclusion.strict h m p q n⟩

theorem gap :
    D = Icc 0 1 ∨ ∃ δ ∈ Ioo (0:ℝ) 1, ∀ c ∈ D, c < 1 → c ≤ δ :=
  Gap.alternative

#print axioms hull
#print axioms scales
#print axioms proportional
#print axioms mixtures
#print axioms realization
#print axioms ergodic
#print axioms components
#print axioms singular
#print axioms action
#print axioms geometry
#print axioms chain
#print axioms gap

end SliceOscillations.Scalars.Statement
