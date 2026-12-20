import SliceOscillations.Visits.ZeroLimits

/-! Even the full weighted statistic has infimum zero over arbitrarily
late observation starts, uniformly in every choice of the phase set.
The observed starting angle can also be prescribed. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Visits.Collapse

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Distribution Orbit Averages.Maximal ZeroLimits BlockEstimate

variable {a : ℕ → ℝ} {v : Circle}

def sum (a : ℕ → ℝ) (n s r : ℕ) :=
  avg (fun j => Stable.cost ((r+j) • Rotation.shift) (MovingPairs.energy a s (r+j) n))

theorem dominates (a : ℕ → ℝ) (V : Set Torus) (n s r m : ℕ) :
    statistic a V n s r m ≤ sum a n s r m := by
  apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ (m:ℝ)⁻¹)
  apply Finset.sum_le_sum
  intro j _
  by_cases b : (r+j) • Rotation.shift ∈ V
  · rw [Stable.weighted,indicator_of_mem b]
  rw [Stable.weighted,indicator_of_notMem b]
  unfold Stable.cost
  positivity

theorem vanishes {s : ℕ → ℕ} (h : Silent a s) (n r m : ℕ) :
    Tendsto (fun j => sum a n (s j) r m) atTop (𝓝 0) :=
  ZeroLimits.finite (f := fun i j =>
    Stable.cost ((r+j) • Rotation.shift) (MovingPairs.energy a (s i) (r+j) n))
    (fun j => ZeroLimits.cost h n (r+j) _) m

theorem late (h : GrowingWindows.Law v a) (n r m L : ℕ) (u : Circle) {ε : ℝ} (p : 0 < ε) :
    ∃ s ≥ L, dist (v * spin s) u < ε ∧ ∀ V : Set Torus, statistic a V n s r m < ε := by
  obtain ⟨s,b,c,g⟩ := extract h u
  have z := (vanishes g n r m).eventually (gt_mem_nhds p)
  obtain ⟨j,d,e,t⟩ := ((b.eventually (eventually_ge_atTop L)).and
    ((Metric.tendsto_nhds.mp c ε p).and z)).exists
  exact ⟨s j,d,e,fun V => lt_of_le_of_lt (dominates _ V _ _ _ _) t⟩

theorem diagonal (h : GrowingWindows.Law v a) (L : ℕ → ℕ) (u : Circle) :
    ∃ s : ℕ → ℕ, (∀ n, L n ≤ s n) ∧ Tendsto (fun n => v * spin (s n)) atTop (𝓝 u) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ V : Set Torus, statistic a V n (s n) 0 n < ε := by
  choose s b c g using fun n => late h n 0 n (L n) u
    (show 0 < Truncation.radius n by unfold Truncation.radius; positivity)
  refine ⟨s,b,Metric.tendsto_nhds.mpr ?_,fun ε p => ?_⟩
  · intro ε p
    filter_upwards [Truncation.limit.eventually (gt_mem_nhds p)] with n t
    exact (c n).trans t
  filter_upwards [Truncation.limit.eventually (gt_mem_nhds p)] with n t V
  exact (g n V).trans t

end SliceOscillations.Visits.Collapse
