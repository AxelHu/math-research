import SliceOscillations.Visits.Counting
import SliceOscillations.Visits.MovingVisits
import SliceOscillations.Visits.Threshold
import SliceOscillations.Visits.LateRuns
import SliceOscillations.Visits.Collapse

/-! The full-measure observations satisfy both the unrestricted
simultaneous low-count law and the exact upper boundary on linearly shifted blocks. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Visits.Main

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Distribution Orbit LocalControl Counting

theorem unrestricted (d : ℕ) {ε : ℝ} (p : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ {v : Circle} {y : ℝ}, Admissible v y →
      ∀ᶠ n in atTop, ∀ (s : ℕ) (l : Fin d → ℕ) (u : Circle),
        c < MovingVisits.frequency v (CountLaw.sample v y) l u ε s n := by
  obtain ⟨B,t⟩ := CommonGap.one d p
  let L := B+1
  have q : 0 < L := Nat.succ_pos _
  refine ⟨1/(2*(L:ℝ)),by positivity,fun {v y} a => ?_⟩
  obtain ⟨N,g⟩ := t a
  filter_upwards [eventually_ge_atTop (2*(N+L))] with n b s l u
  let f := FrequentRuns.indicator l v (CountLaw.sample v y) u ε
  have h : Gaps f N L := by
    intro r m
    obtain ⟨k,z,x,c⟩ := g r m l u
    exact ⟨k,Nat.lt_succ_of_le z,indicator_of_mem
      (show r+k ∈ FrequentRuns.near l v (CountLaw.sample v y) u ε from ⟨x,c⟩) _⟩
  exact floor_bound (fun _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _) h q s b

theorem all : ∀ᵐ θ : ℝ, ∀ᵐ y ∂volume.restrict (N (Circle.exp θ)),
    let v := Circle.exp θ
    Admissible v y ∧ Orbit.Main.Record v (CountLaw.sample v y) := by
  filter_upwards [Orbit.Main.all,LocalControl.all] with θ u w
  filter_upwards [u,w] with y g a
  exact ⟨a,g.2⟩

end SliceOscillations.Visits.Main
