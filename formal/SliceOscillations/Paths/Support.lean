import SliceOscillations.Paths.Minimal
import SliceOscillations.Paths.Stationary

/-! The two lifts are stationary laws carried by the observed hull. They are
mutually singular, although every stationary support contains the zero section. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Paths.Support

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Tracks Distribution Visits.LocalControl Stationary

variable {x : Torus} {y : ℝ} {μ : Measure Space}

theorem on_graph (law : WindowLaw.Law (e x) (CountLaw.sample (e x) y)) :
    On (Order.actual x y) upper := by
  refine ⟨upper_fixed,?_⟩
  exact (ae_map_iff measurable_graph.aemeasurable (Tracks.closed _ _).measurableSet).mpr
    (lift_ae (GraphLaw.all law))

theorem on_zero (h : Admissible (e x) y)
    (law : WindowLaw.Law (e x) (CountLaw.sample (e x) y)) :
    On (Order.actual x y) lower := by
  refine ⟨lower_fixed,?_⟩
  exact (ae_map_iff continuous_zero.measurable.aemeasurable
    (Tracks.closed _ _).measurableSet).mpr (ae_of_all _ fun z =>
      Minimal.zero_inside h law (mem_range_self z))

theorem stable (f : Fixed μ) : Minimal.Stable μ.support := by
  have pull : (move 1 ⁻¹' μ.support) ∈ ae μ :=
    f.quasiMeasurePreserving.ae (p := fun p => p ∈ μ.support) Measure.support_mem_ae
  exact support_subset_of_isClosed (isClosed_support.preimage (continuous_move 1)) pull

theorem all [IsProbabilityMeasure μ] (h : Admissible (e x) y)
    (u : On (Order.actual x y) μ) : range Tracks.zero ⊆ μ.support := by
  have sub : μ.support ⊆ Order.actual x y :=
    support_subset_of_isClosed (Tracks.closed _ _) u.2
  have full : ∀ᵐ p ∂μ, p ∈ μ.support := Measure.support_mem_ae
  exact Minimal.contains (fun _ => Order.under h) sub full.exists isClosed_support (stable u.1)

theorem lower_support : lower.support = range Tracks.zero := by
  have h : range Tracks.zero ∈ ae lower := by
    exact (ae_map_iff continuous_zero.measurable.aemeasurable
      Minimal.closed_zero.measurableSet).mpr (ae_of_all _ fun z => mem_range_self z)
  have sub := support_subset_of_isClosed Minimal.closed_zero h
  have full : ∀ᵐ p ∂lower, p ∈ lower.support := Measure.support_mem_ae
  refine Subset.antisymm sub
    (Minimal.contains ?_ sub full.exists isClosed_support (stable lower_fixed))
  rintro _ ⟨z,rfl⟩ i
  exact ⟨le_rfl,Statistics.nonneg _⟩

theorem singular : upper (range Tracks.zero) = 0 := by
  rw [upper,Measure.map_apply measurable_graph Minimal.closed_zero.measurableSet]
  refine measure_eq_zero_iff_ae_notMem.mpr ?_
  filter_upwards [lift_ae LengthLaw.pos] with z p m
  obtain ⟨u,g⟩ := m
  have e := congrArg (fun w : Space => w.2 0) g
  apply p.ne'
  simpa only [Tracks.graph,Tracks.zero,turn,zero_smul,add_zero,Pi.zero_apply] using e.symm

end SliceOscillations.Paths.Support
