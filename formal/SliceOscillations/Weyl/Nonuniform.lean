import SliceOscillations.Weyl.ReturnBound
import SliceOscillations.Weyl.Pairing

/-! The fixed-lag answers and the answers after optimizing the lag at
each length have different limits. Both cutoffs may diverge arbitrarily fast. -/

noncomputable section
set_option maxHeartbeats 420000
set_option maxRecDepth 4096
namespace SliceOscillations.Weyl.Nonuniform

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Paths Tracks Distribution

def windows (a : ℕ → ℝ) (n L K : ℕ) (δ : ℝ) :=
  {r | ∃ s ≥ L, ∃ k ≥ K, dist (k • Rotation.shift) 0 < δ ∧ r = Differences.gap a k s n}

def costs (K : ℕ) (δ : ℝ) :=
  {r | ∃ k ≥ K, dist (k • Rotation.shift) 0 < δ ∧ r = Differences.cost k}

variable {x : Torus} {y : ℝ} {d : ℕ → ℝ}

theorem optimized (h : Paths.Main.Good x y) (L K : ℕ → ℕ)
    (p : ∀ n, 0 < d n) (t : Tendsto d atTop (𝓝 0)) :
    Tendsto (fun n => sSup (windows (CountLaw.sample (e x) y) n (L n) (K n) (d n)))
      atTop (𝓝 MaxPair.moment) := by
  refine Metric.tendsto_nhds.mpr fun ε a => ?_
  obtain ⟨δ,m,w⟩ := ReturnBound.uniform h (half_pos a)
  filter_upwards [w,t.eventually (gt_mem_nhds m),eventually_gt_atTop 0] with n u b g
  let A := windows (CountLaw.sample (e x) y) n (L n) (K n) (d n)
  have r : ∀ z ∈ A, z ≤ MaxPair.moment + ε/2 := by
    rintro _ ⟨s,_,k,_,q,rfl⟩
    exact (u s k (q.trans b)).le
  obtain ⟨s,l,k,j,c,hit⟩ := Pairing.realize h g (sub_lt_self MaxPair.moment a) (p n) 0 (L n) (K n)
  have v : Differences.gap (CountLaw.sample (e x) y) k s n ∈ A := ⟨s,l,k,j,c,rfl⟩
  have hi : sSup A ≤ MaxPair.moment + ε/2 := csSup_le ⟨_,v⟩ r
  have lo : MaxPair.moment - ε < sSup A := hit.trans_le (le_csSup ⟨_,r⟩ v)
  change dist (sSup A) MaxPair.moment < ε
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith

theorem fixed (K : ℕ → ℕ) (p : ∀ n, 0 < d n) (t : Tendsto d atTop (𝓝 0)) :
    Tendsto (fun n => sSup (costs (K n) (d n))) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε a => ?_
  obtain ⟨δ,m,w⟩ := ReturnBound.small (half_pos a)
  filter_upwards [t.eventually (gt_mem_nhds m)] with n b
  let A := costs (K n) (d n)
  have r : ∀ z ∈ A, z ≤ ε/2 := by
    rintro _ ⟨k,_,q,rfl⟩
    exact (w k (q.trans b)).le
  obtain ⟨M,h⟩ := Syndetic.visits (U := ball (0:Torus) (d n)) isOpen_ball ⟨_,mem_ball_self (p n)⟩
  obtain ⟨k,u,_,q⟩ := h (K n + 1)
  have v : Differences.cost k ∈ A := ⟨k,by omega,q,rfl⟩
  have lo : 0 < sSup A := (Differences.positive (show 0 < k by omega)).trans_le (le_csSup ⟨_,r⟩ v)
  have hi : sSup A ≤ ε/2 := csSup_le ⟨_,v⟩ r
  change dist (sSup A) 0 < ε
  rw [Real.dist_eq,sub_zero,abs_of_pos lo]
  linarith

end SliceOscillations.Weyl.Nonuniform
