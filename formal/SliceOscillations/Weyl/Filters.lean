import SliceOscillations.Weyl.Radial
import SliceOscillations.Weyl.Envelope

/-! Finite signed filters with continuous phase-dependent weights. All
real positive powers are permitted, including powers below one. -/

noncomputable section
set_option maxHeartbeats 420000
set_option maxRecDepth 4096
namespace SliceOscillations.Weyl.Filters

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Paths Tracks Scalars Proportions

variable {d : ℕ}

def linear (l : Fin d → ℕ) (w : Torus → Fin d → ℝ) (p : Space) :=
  ∑ j, w p.1 j * p.2 (l j)

def test (l : Fin d → ℕ) (w : Torus → Fin d → ℝ) (r : ℝ) (p : Space) :=
  |linear l w p| ^ r

variable {x : Torus} {y : ℝ} {w : Torus → Fin d → ℝ} {r : ℝ}

theorem continuous (l : Fin d → ℕ) (f : Continuous w) (a : 0 < r) :
    Continuous (test l w r) := by
  have h : Continuous (linear l w) := by
    unfold linear
    exact continuous_finset_sum _ fun j _ =>
      ((continuous_apply j).comp (f.comp continuous_fst)).mul
        ((continuous_apply _).comp continuous_snd)
  exact h.abs.rpow_const fun _ => Or.inr a.le

theorem scales (l : Fin d → ℕ) (w : Torus → Fin d → ℝ) (z : Torus) (c : ℝ) :
    linear l w (draw c z) = c * linear l w (Tracks.graph z) := by
  simp only [linear,draw,Tracks.graph,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem vanishes (l : Fin d → ℕ) (w : Torus → Fin d → ℝ) (a : 0 < r) (z : Torus) :
    test l w r (Tracks.zero z) = 0 := by
  simp [test,linear,Tracks.zero,Real.zero_rpow a.ne']

theorem between (l : Fin d → ℕ) (w : Torus → Fin d → ℝ) (a : 0 < r) :
    Radial.Between (test l w r) := by
  intro z c m
  rw [vanishes _ _ a]
  unfold test
  rw [scales,abs_mul,abs_of_nonneg m.1]
  have b := mul_nonneg m.1 (abs_nonneg (linear l w (Tracks.graph z)))
  exact ⟨Real.rpow_nonneg b _,Real.rpow_le_rpow b
    (mul_le_of_le_one_left (abs_nonneg _) m.2) a.le⟩

theorem all (h : Paths.Main.Good x y) (l : Fin d → ℕ) (f : Continuous w) (a : 0 < r) :
    Exact.Range (Optimal.start x y) (test l w r) 0 (Radial.angular (test l w r)) := by
  have u := Radial.all h (continuous l f a) (between l w a)
  simpa only [Radial.floorValue,vanishes l w a,integral_zero] using u

end SliceOscillations.Weyl.Filters
