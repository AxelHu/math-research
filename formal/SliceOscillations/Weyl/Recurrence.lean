import SliceOscillations.Weyl.Nonuniform

/-! A fixed sufficiently close return controls every point in the closed
forward orbit, simultaneously for all sufficiently long windows. -/

noncomputable section
set_option maxHeartbeats 420000
set_option maxRecDepth 4096
namespace SliceOscillations.Weyl.Recurrence

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Paths Tracks Distribution

variable {x : Torus} {y : ℝ}

theorem extend (h : Paths.Main.Good x y) {η : ℝ} {k : ℕ} (b : Differences.cost k < η) :
    ∀ᶠ n in atTop, ∀ p ∈ Weyl.Windows.orbit (Optimal.start x y),
      (∑ i ∈ Finset.range n, (p.2 (i+k)-p.2 i)^2) ≤ n * η := by
  obtain ⟨ε,a,d⟩ := exists_between b
  have t := (Differences.exact h k).2 (ε - Differences.cost k) (sub_pos.mpr a)
  filter_upwards [t,eventually_gt_atTop 0] with n w g
  have m : IsClosed {q | Weyl.Windows.obs n (Differences.test k) q ≤ η} :=
    isClosed_le (Weyl.Windows.continuous_obs (Differences.continuous k) n) continuous_const
  have sub : Weyl.Windows.orbit (Optimal.start x y) ⊆
      {q | Weyl.Windows.obs n (Differences.test k) q ≤ η} := by
    refine closure_minimal ?_ m
    rintro _ ⟨s,rfl⟩
    have r := (w.1 s).2
    rw [Weyl.Windows.formula] at r
    exact r.le.trans (by linarith : Differences.cost k + (ε - Differences.cost k) ≤ η)
  intro p u
  have j : Weyl.Windows.obs n (Differences.test k) p ≤ η := sub u
  rw [Weyl.Windows.obs,Differences.sequence,Averages.Maximal.avg,
    inv_mul_le_iff₀ (by positivity : 0 < (n:ℝ))] at j
  exact j

theorem choose (h : Paths.Main.Good x y) {η δ : ℝ} (a : 0 < η) (b : 0 < δ) :
    ∃ k : ℕ, 0 < k ∧ dist (k • Rotation.shift) 0 < δ ∧
      ∀ᶠ n in atTop, ∀ p ∈ Weyl.Windows.orbit (Optimal.start x y),
        (∑ i ∈ Finset.range n, (p.2 (i+k)-p.2 i)^2) ≤ n * η := by
  obtain ⟨r,d,w⟩ := ReturnBound.small a
  obtain ⟨_,u⟩ := Syndetic.visits (U := ball (0:Torus) (min r δ))
    isOpen_ball ⟨_,mem_ball_self (lt_min d b)⟩
  obtain ⟨k,g,_,q⟩ := u 1
  obtain ⟨t,v⟩ := lt_min_iff.mp (mem_ball.mp q)
  exact ⟨k,g,v,extend h (w k t)⟩

end SliceOscillations.Weyl.Recurrence
