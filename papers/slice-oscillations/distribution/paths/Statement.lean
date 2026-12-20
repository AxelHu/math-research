import SliceOscillations.Paths

/-! A count record uses one coordinate for the level, and multiplicity at
projected overlaps. X is the set of limits in the full product topology. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Paths.Statement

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

def silent (z : Torus) : Space := (z,0)

def angular (z : Torus) : Space := (z,fun i => l (turn i z))

def prox (p q : Space) : Prop :=
  ∃ (r : Space) (s : ℕ → ℕ), Tendsto s atTop atTop ∧
    Tendsto (fun j => advance (s j) p) atTop (𝓝 r) ∧
    Tendsto (fun j => advance (s j) q) atTop (𝓝 r)

def base : Measure Torus := ((volume : Measure Torus) univ)⁻¹ • volume

def high : Measure Space := base.map angular

def low : Measure Space := base.map silent

def carried (K : Set Space) (μ : Measure Space) : Prop :=
  MeasurePreserving (advance 1) μ μ ∧ ∀ᵐ p ∂μ, p ∈ K

def pair (p q : Space) := p.1 = q.1 ∧ (∀ i, 0 ≤ p.2 i) ∧ ∀ i, p.2 i ≤ q.2 i

theorem hull (x : Torus) (y : ℝ) : X x y = Order.actual x y := by
  ext p
  exact ⟨fun ⟨_,h,c⟩ => Limits.enters h c,fun m => Limits.extract m⟩

theorem compact : ∀ᵐ θ : ℝ, ∀ᵐ y ∂volume.restrict (N (Circle.exp θ)),
    let x := (θ : Torus)
    IsCompact (X x y) ∧ (∀ n, advance n '' X x y = X x y) ∧
      ∀ p ∈ X x y, ∀ i, p.2 i ∈ Icc 0 (l (turn i p.1)) := by
  filter_upwards [Main.typical] with θ h
  filter_upwards [h] with y u x
  rw [hull]
  exact ⟨Order.compact u.1,Backward.actual u.1,fun _ => Order.under u.1⟩

theorem collapsed : ∀ᵐ θ : ℝ, ∀ᵐ y ∂volume.restrict (N (Circle.exp θ)),
    let x := (θ : Torus)
    (∀ z w : Torus, ∃ s : ℕ → ℕ, Tendsto s atTop atTop ∧
      ∀ p ∈ X x y, p.1 = z →
        Tendsto (fun j => advance (s j) p) atTop (𝓝 (silent w))) ∧
    (∀ p ∈ X x y, ∀ q ∈ X x y, prox p q ↔ p.1 = q.1) := by
  filter_upwards [Main.typical] with θ h
  filter_upwards [h] with y u x
  rw [hull]
  refine ⟨fun z w => ?_,fun _ m _ n => Fibres.iff (Order.under u.1 m) (Order.under u.1 n)⟩
  obtain ⟨s,b,c⟩ := Fibres.together z w
  exact ⟨s,b,fun _ m => c _ (Order.under u.1 m)⟩

theorem minimal : ∀ᵐ θ : ℝ, ∀ᵐ y ∂volume.restrict (N (Circle.exp θ)),
    let x := (θ : Torus)
    range silent ⊆ X x y ∧ IsClosed (range silent) ∧
      (∀ p ∈ range silent, advance 1 p ∈ range silent) ∧
      ∀ K ⊆ X x y, K.Nonempty → IsClosed K → (∀ p ∈ K, advance 1 p ∈ K) →
        range silent ⊆ K := by
  filter_upwards [Main.typical] with θ h
  filter_upwards [h] with y u x
  rw [hull]
  exact ⟨Minimal.zero_inside u.1 u.2,Minimal.closed_zero,Minimal.stable_zero,
    fun _ => Minimal.contains (fun _ => Order.under u.1)⟩

theorem phase_factor : ∀ᵐ θ : ℝ, ∀ᵐ y ∂volume.restrict (N (Circle.exp θ)),
    let x := (θ : Torus)
    ∀ (Y : Type*) [MetricSpace Y] (F : Space → Y), ContinuousOn F (X x y) →
      (∀ p ∈ X x y, ∀ q ∈ X x y,
        dist (F (advance 1 p)) (F (advance 1 q)) = dist (F p) (F q)) →
      ∃! g : Torus → Y, Continuous g ∧ ∀ p ∈ X x y, F p = g p.1 := by
  filter_upwards [Main.typical] with θ h
  filter_upwards [h] with y u x
  rw [hull]
  exact fun _ _ _ => Factor.descends (Minimal.stable _ _) (Tracks.closed _ _)
    (fun _ => Order.under u.1) (Minimal.zero_inside u.1 u.2)

theorem residual : ∀ᵐ θ : ℝ, ∀ᵐ y ∂volume.restrict (N (Circle.exp θ)),
    let x := (θ : Torus)
    ∀ᶠ z in _root_.residual Torus, {p ∈ X x y | p.1 = z} = {silent z} := by
  filter_upwards [Main.typical] with θ h
  filter_upwards [h] with y u x
  rw [hull]
  exact Minimal.generic u.1 u.2

theorem typical : ∀ᵐ θ : ℝ, ∀ᵐ y ∂volume.restrict (N (Circle.exp θ)),
    let x := (θ : Torus)
    ∀ᵐ z : Torus, angular z ∈ X x y ∧ angular z ≠ silent z ∧
      prox (angular z) (silent z) ∧ liminf (angular z).2 atTop = 0 ∧
      limsup (angular z).2 atTop = essSup l volume ∧
      Tendsto (fun n : ℕ => (n:ℝ)⁻¹ * ∑ i ∈ Finset.range n, (angular z).2 i)
        atTop (𝓝 bar) := by
  filter_upwards [Main.typical] with θ h
  filter_upwards [h] with y u x
  rw [hull]
  exact Main.angular u

theorem stationary : ∀ᵐ θ : ℝ, ∀ᵐ y ∂volume.restrict (N (Circle.exp θ)),
    let x := (θ : Torus)
    IsProbabilityMeasure low ∧ IsProbabilityMeasure high ∧
      carried (X x y) low ∧ carried (X x y) high ∧
      Ergodic (advance 1) low ∧ Ergodic (advance 1) high ∧ high ⟂ₘ low ∧
      low.support = range silent ∧ high (range silent) = 0 ∧
      (∫ p, p.2 0 ∂low) = 0 ∧ (∫ p, p.2 0 ∂high) = bar ∧ 0 < bar ∧ bar < essSup l volume := by
  filter_upwards [Main.typical] with θ h
  filter_upwards [h] with y u x
  rw [hull]
  exact ⟨Stationary.lower_prob,Stationary.upper_prob,Support.on_zero u.1 u.2,Support.on_graph u.2,
    Endpoints.low,Endpoints.high,Endpoints.disjoint,Support.lower_support,Support.singular,
    Score.lower_value,Score.upper_value,Distribution.Statistics.pos,Distribution.Statistics.strict⟩

theorem angularity : ∀ᵐ θ : ℝ, ∀ᵐ y ∂volume.restrict (N (Circle.exp θ)),
    let x := (θ : Torus)
    ∀ (μ : Measure Space) [IsProbabilityMeasure μ], carried (X x y) μ →
      μ.map Prod.fst = base ∧ range silent ⊆ μ.support ∧
      (∫ p, p.2 0 ∂μ) ∈ Icc 0 bar ∧
      ((∫ p, p.2 0 ∂μ) = 0 ↔ μ = low) ∧ ((∫ p, p.2 0 ∂μ) = bar ↔ μ = high) := by
  filter_upwards [Main.typical] with θ h
  filter_upwards [h] with y u x
  rw [hull]
  exact fun _ _ => Main.measures u

theorem order : ∀ᵐ θ : ℝ, ∀ᵐ y ∂volume.restrict (N (Circle.exp θ)),
    let x := (θ : Torus)
    ∀ (μ : Measure Space) [IsProbabilityMeasure μ], carried (X x y) μ →
      ∀ F : Space → ℝ, Measurable F → (∀ p q, pair p q → F p ≤ F q) →
      Integrable F low → Integrable F high →
      Integrable F μ ∧ (∫ p, F p ∂μ) ∈ Icc (∫ p, F p ∂low) (∫ p, F p ∂high) ∧
      ∀ k : ℕ, (∀ p q, pair p q → p.2 k < q.2 k → F p < F q) →
        ((∫ p, F p ∂μ) = (∫ p, F p ∂low) ↔ μ = low) ∧
        ((∫ p, F p ∂μ) = (∫ p, F p ∂high) ↔ μ = high) := by
  filter_upwards [Main.typical] with θ h
  filter_upwards [h] with y u x
  rw [hull]
  exact fun _ _ t _ => Main.order u t

#print axioms hull
#print axioms compact
#print axioms collapsed
#print axioms minimal
#print axioms phase_factor
#print axioms residual
#print axioms typical
#print axioms stationary
#print axioms angularity
#print axioms order

end SliceOscillations.Paths.Statement
