import SliceOscillations.Paths.Endpoints

/-! Stochastic order on entire records. The angle is coupled identically.
A measurable monotone functional needs integrability only at the two endpoint
laws, even when it sees infinitely many coordinates. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Paths.Comparison

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Tracks Distribution Visits.LocalControl Stationary

def silent (p : Space) := Tracks.zero p.1

def angular (p : Space) := Tracks.graph p.1

def Ordered (p q : Space) : Prop := p.1 = q.1 ∧ (∀ i, 0 ≤ p.2 i) ∧ p.2 ≤ q.2

def Increasing (F : Space → ℝ) : Prop := ∀ p q, Ordered p q → F p ≤ F q

def Strict (F : Space → ℝ) (i : ℕ) : Prop :=
  ∀ p q : Space, Ordered p q → p.2 i < q.2 i → F p < F q

theorem bracket {p : Space} (h : Order.Under p) :
    Ordered (silent p) p ∧ Ordered p (angular p) :=
  ⟨⟨rfl,fun _ => le_rfl,fun i => (h i).1⟩,⟨rfl,fun i => (h i).1,fun i => (h i).2⟩⟩

variable {x : Torus} {y : ℝ} {μ : Measure Space} [IsProbabilityMeasure μ]

theorem bottom (h : Fixed μ) : MeasurePreserving silent μ lower := by
  refine ⟨Tracks.continuous_zero.measurable.comp measurable_fst,?_⟩
  rw [lower,← Marginal.angular h,Measure.map_map Tracks.continuous_zero.measurable measurable_fst]
  rfl

theorem top (h : Fixed μ) : MeasurePreserving angular μ upper := by
  refine ⟨measurable_graph.comp measurable_fst,?_⟩
  rw [upper,← Marginal.angular h,Measure.map_map measurable_graph measurable_fst]
  rfl

omit [IsProbabilityMeasure μ] in
theorem integrate {ν : Measure Space} {f : Space → Space} (h : MeasurePreserving f μ ν)
    {F : Space → ℝ} (m : Measurable F) : (∫ p, (F ∘ f) p ∂μ) = ∫ p, F p ∂ν := by
  simp only [comp_apply]
  rw [← integral_map h.measurable.aemeasurable m.aestronglyMeasurable,h.map_eq]

variable {F : Space → ℝ}

omit [IsProbabilityMeasure μ] in
theorem compares (h : Admissible (e x) y) (u : On (Order.actual x y) μ)
    (b : Increasing F) : F ∘ silent ≤ᵐ[μ] F ∧ F ≤ᵐ[μ] F ∘ angular :=
  ⟨u.2.mono fun _ t => b _ _ (bracket (Order.under h t)).1,
   u.2.mono fun _ t => b _ _ (bracket (Order.under h t)).2⟩

theorem range (h : Admissible (e x) y) (u : On (Order.actual x y) μ)
    (m : Measurable F) (b : Increasing F) (l : Integrable F lower) (a : Integrable F upper) :
    Integrable F μ ∧ (∫ p, F p ∂μ) ∈ Icc (∫ p, F p ∂lower) (∫ p, F p ∂upper) := by
  obtain ⟨d,q⟩ := compares h u b
  have g := (bottom u.1).integrable_comp_of_integrable l
  have r := (top u.1).integrable_comp_of_integrable a
  have i := integrable_of_le_of_le m.aestronglyMeasurable d q g r
  rw [← integrate (bottom u.1) m,← integrate (top u.1) m]
  exact ⟨i,integral_mono_ae g i d,integral_mono_ae i r q⟩

end SliceOscillations.Paths.Comparison
