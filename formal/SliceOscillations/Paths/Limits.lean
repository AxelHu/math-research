import SliceOscillations.Paths.Tracks

/-! Finite-window approximation is equivalent to convergence along one
sequence tending to infinity in the product topology. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Paths.Limits

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Tracks Orbit

variable {x : Torus} {a : ℕ → ℝ} {p : Space}

theorem enters {s : ℕ → ℕ} (h : Tendsto s atTop atTop)
    (c : Tendsto (fun j => trace x a (s j)) atTop (𝓝 p)) :
    p ∈ hull x a := by
  intro d L
  refine isClosed_closure.mem_of_tendsto
    (((continuous_take d).tendsto p).comp c) ?_
  filter_upwards [h.eventually (eventually_ge_atTop L)] with j t
  exact subset_closure ⟨s j,t,rfl⟩

theorem extract (h : p ∈ hull x a) :
    ∃ s : ℕ → ℕ, Tendsto s atTop atTop ∧
      Tendsto (fun j => trace x a (s j)) atTop (𝓝 p) := by
  have each (j : ℕ) : ∃ n ≥ j, dist (take j (trace x a n)) (take j p) < Truncation.radius j := by
    obtain ⟨_,⟨n,b,rfl⟩,t⟩ := Metric.mem_closure_iff.mp (h j j)
      (Truncation.radius j) (by unfold Truncation.radius; positivity)
    exact ⟨n,b,by rwa [dist_comm]⟩
  choose s b u using each
  refine ⟨s,tendsto_atTop_mono b tendsto_id,?_⟩
  have low (j : ℕ) := max_lt_iff.mp (show
      max (dist (trace x a (s j)).1 p.1)
        (dist (take j (trace x a (s j))).2 (take j p).2) < Truncation.radius j from u j)
  have fst : Tendsto (fun j => (trace x a (s j)).1) atTop (𝓝 p.1) := by
    refine Metric.tendsto_nhds.mpr fun ε t => ?_
    filter_upwards [Truncation.limit.eventually (gt_mem_nhds t)] with j l
    exact (low j).1.trans l
  refine fst.prodMk_nhds (tendsto_pi_nhds.mpr fun i => Metric.tendsto_nhds.mpr fun ε t => ?_)
  filter_upwards [Truncation.limit.eventually (gt_mem_nhds t),eventually_gt_atTop i] with j l ij
  exact (dist_le_pi_dist (take j (trace x a (s j))).2 (take j p).2 ⟨i,ij⟩).trans_lt
    ((low j).2.trans l)

theorem forward (h : p ∈ hull x a) (k : ℕ) : move k p ∈ hull x a := by
  obtain ⟨s,t,c⟩ := extract h
  refine enters (s := fun j => s j + k) ((tendsto_add_atTop_nat k).comp t) ?_
  have d := ((continuous_move k).tendsto p).comp c
  simpa only [comp_def,trace,move_add] using d

end SliceOscillations.Paths.Limits
