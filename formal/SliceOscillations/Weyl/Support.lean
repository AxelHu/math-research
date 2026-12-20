import SliceOscillations.Weyl.Invariance

/-! An invariant measure carried by the entire forward orbit closure
is already carried by the limiting hull. This includes windows starting at zero. -/

noncomputable section
set_option maxHeartbeats 420000
set_option maxRecDepth 4096
namespace SliceOscillations.Weyl.Support

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Paths Tracks Stationary Windows Invariance

variable {p : Space} {μ : Measure Space}

theorem tail (p : Space) (d L : ℕ) :
    MapsTo (take d ∘ move L) (orbit p) (closure (views p.1 p.2 d L)) := by
  refine MapsTo.closure ?_ ((continuous_take d).comp (continuous_move L))
  rintro _ ⟨j,rfl⟩
  exact ⟨j+L,Nat.le_add_left _ _,congrArg (take d) (move_add p j L).symm⟩

theorem on_hull (a : Fixed μ) (c : ∀ᵐ q ∂μ, q ∈ orbit p) :
    On (hull p.1 p.2) μ := by
  refine ⟨a,?_⟩
  change ∀ᵐ q ∂μ, ∀ d L, take d q ∈ closure (views p.1 p.2 d L)
  refine ae_all_iff.mpr fun d => ae_all_iff.mpr fun L => ?_
  have u := Stationary.step a L
  have m : IsClosed {q | take d q ∈ closure (views p.1 p.2 d L)} :=
    isClosed_closure.preimage (continuous_take d)
  rw [← u.map_eq]
  apply (ae_map_iff u.measurable.aemeasurable m.measurableSet).mpr
  exact c.mono fun _ b => tail p d L b

theorem select (h : IsCompact (orbit p)) (s n : ℕ → ℕ) (t : Tendsto n atTop atTop) :
    ∃ ν : FiniteMeasure Space, IsProbabilityMeasure (ν : Measure Space) ∧
      On (hull p.1 p.2) (ν : Measure Space) ∧ Converges p s n ν := by
  obtain ⟨ν,m,l⟩ := Invariance.extract h s n
  refine ⟨ν,Invariance.probability t l,on_hull (Invariance.fixed t l) ?_,l⟩
  rw [FiniteMeasure.null_iff_toMeasure_null] at m
  exact m

end SliceOscillations.Weyl.Support
