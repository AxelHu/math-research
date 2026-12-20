import SliceOscillations.Weyl.Exact

/-! Each end of the limiting interval is a limit of actual suprema or
infima. A lower cutoff on starts may grow at any rate. -/

noncomputable section
set_option maxHeartbeats 420000
set_option maxRecDepth 4096
namespace SliceOscillations.Weyl.Envelope

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Paths.Tracks Extrema.BlockMath

def targets (a : ℕ → ℝ) (s n : ℕ) := (fun j => block a j n) '' Ici s

theorem occupied (a : ℕ → ℝ) (s n : ℕ) : (targets a s n).Nonempty :=
  ⟨_,s,by simp,rfl⟩

variable {p : Space} {F : Space → ℝ} {u v : ℝ}

theorem upper (h : Exact.Range p F u v) (L : ℕ → ℕ) :
    Tendsto (fun n => sSup (targets (Windows.sequence p F) (L n) n)) atTop (𝓝 v) := by
  refine Metric.tendsto_nhds.mpr fun ε t => ?_
  filter_upwards [h.2 (ε/2) (half_pos t)] with n a
  let S := targets (Windows.sequence p F) (L n) n
  have b : ∀ z ∈ S, z ≤ v+ε/2 := by
    rintro _ ⟨i,_,rfl⟩
    exact (a.1 i).2.le
  have hi : sSup S ≤ v+ε/2 := csSup_le (occupied _ _ _) b
  obtain ⟨s,d,w⟩ := a.2 (L n) v ⟨h.1,le_rfl⟩
  have lo : Windows.mean p F s n ≤ sSup S := le_csSup ⟨_,b⟩ ⟨s,d,rfl⟩
  change dist (sSup S) v < ε
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith [(abs_lt.mp w).1]

theorem lower (h : Exact.Range p F u v) (L : ℕ → ℕ) :
    Tendsto (fun n => sInf (targets (Windows.sequence p F) (L n) n)) atTop (𝓝 u) := by
  refine Metric.tendsto_nhds.mpr fun ε t => ?_
  filter_upwards [h.2 (ε/2) (half_pos t)] with n a
  let S := targets (Windows.sequence p F) (L n) n
  have b : ∀ z ∈ S, u-ε/2 ≤ z := by
    rintro _ ⟨i,_,rfl⟩
    exact (a.1 i).1.le
  have lo : u-ε/2 ≤ sInf S := le_csInf (occupied _ _ _) b
  obtain ⟨s,d,w⟩ := a.2 (L n) u ⟨le_rfl,h.1⟩
  have hi : sInf S ≤ Windows.mean p F s n := csInf_le ⟨_,b⟩ ⟨s,d,rfl⟩
  change dist (sInf S) u < ε
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith [(abs_lt.mp w).2]

end SliceOscillations.Weyl.Envelope
