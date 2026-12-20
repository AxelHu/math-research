import SliceOscillations.Orbit

/-! Every direction with the identically zero record is a subsequential
limit of the shifted data. The single sequence of shifts works for
all fixed finite windows and lags at once. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Visits.ZeroLimits

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Distribution Orbit Averages.Maximal

variable {a : ℕ → ℝ} {v : Circle}

def Silent (a : ℕ → ℝ) (s : ℕ → ℕ) : Prop :=
  ∀ i, Tendsto (fun j => a (s j+i)) atTop (𝓝 0)

theorem extract (h : GrowingWindows.Law v a) (u : Circle) :
    ∃ s : ℕ → ℕ, Tendsto s atTop atTop ∧
      Tendsto (fun j => v * spin (s j)) atTop (𝓝 u) ∧ Silent a s := by
  choose s b d z using fun n => FrequentRuns.long h n n u
    (show 0 < Truncation.radius n by unfold Truncation.radius; positivity)
  refine ⟨s,tendsto_atTop_mono b tendsto_id,Metric.tendsto_nhds.mpr ?_,fun i =>
    Metric.tendsto_nhds.mpr ?_⟩
  · intro ε p
    filter_upwards [Truncation.limit.eventually (gt_mem_nhds p)] with n t
    exact (d n).trans t
  intro ε p
  filter_upwards [Truncation.limit.eventually (gt_mem_nhds p),eventually_gt_atTop i] with n t f
  rw [Real.dist_eq,sub_zero]
  exact (z n i f).trans t

theorem finite {f : ℕ → ℕ → ℝ} (h : ∀ i, Tendsto (fun j => f j i) atTop (𝓝 0))
    (n : ℕ) : Tendsto (fun j => avg (f j) n) atTop (𝓝 0) := by
  have p : Tendsto (fun j => ∑ i ∈ Finset.range n, f j i) atTop
      (𝓝 (∑ _i ∈ Finset.range n, (0:ℝ))) :=
    tendsto_finset_sum _ fun i _ => h i
  simpa only [avg,Finset.sum_const_zero,mul_zero] using p.const_mul (n:ℝ)⁻¹

theorem increments {s : ℕ → ℕ} (h : Silent a s) (n k : ℕ) :
    Tendsto (fun j => MovingPairs.energy a (s j) k n) atTop (𝓝 0) := by
  let f := fun j i => Pairs.squaredGap a k (i+s j)
  have g (i : ℕ) : Tendsto (fun j => f j i) atTop (𝓝 0) := by
    have p := ((h (i+k)).sub (h i)).pow 2
    simpa only [f,Pairs.squaredGap,Nat.add_comm i (s _),Nat.add_assoc,Nat.add_left_comm i (s _) k,sub_zero,
      zero_pow (by decide : 2 ≠ 0)] using p
  simpa only [MovingPairs.energy,f,zero_div] using (finite g n).div_const 2

theorem cost {s : ℕ → ℕ} (h : Silent a s) (n k : ℕ) (x : Torus) :
    Tendsto (fun j => Stable.cost x (MovingPairs.energy a (s j) k n)) atTop (𝓝 0) := by
  have p := (Real.continuous_sqrt.continuousAt.tendsto.comp
    ((increments h n k).div_const ‖x‖)).div_const ‖x‖
  simpa only [Stable.cost,comp_def,zero_div,Real.sqrt_zero] using p

end SliceOscillations.Visits.ZeroLimits
