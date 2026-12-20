import SliceOscillations.Paths

/-! An explicit common strip width for one level of the Gaussian grid.
The improved digit bound is used only to estimate the first omitted tail. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Strips.Tail

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

theorem digit (a : Letter) : ‖tiny.digit a‖ ≤ 17/2 := by
  have u := coord_bound (pair 6 a).1
  have w := coord_bound (pair 6 a).2
  have c : ‖grid 6 a‖^2 ≤ (17/2:ℝ)^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    have r : (coord (pair 6 a).1:ℝ)^2 ≤ ((6:ℕ):ℝ)^2 :=
      sq_le_sq.mpr (u.trans (le_abs_self _))
    have t : (coord (pair 6 a).2:ℝ)^2 ≤ ((6:ℕ):ℝ)^2 :=
      sq_le_sq.mpr (w.trans (le_abs_self _))
    change (coord (pair 6 a).1:ℝ) * coord (pair 6 a).1 +
      (coord (pair 6 a).2:ℝ) * coord (pair 6 a).2 ≤ _
    norm_num at r t
    nlinarith
  exact (le_abs_self _).trans ((sq_le_sq.mp c).trans_eq (abs_of_pos (by norm_num)))

def fine : System 169 := {tiny with
  C := 17/2
  hC := by norm_num
  bd := digit}

theorem tail (x : Stream) : ‖tiny.b⁻¹ * tiny.code x‖ ≤ 17/248 :=
  (fine.tail_bound x).trans (by norm_num [fine,tiny])

set_option maxRecDepth 4096

variable {v : Circle} {y : ℝ} {a b : Word 1}

theorem close (m : a ∈ hit v y univ 1) :
    |project v (tiny.digit (a 0))-y| ≤ 17/248 := by
  obtain ⟨_,⟨_,⟨x,rfl⟩,rfl⟩,rfl⟩ := (hit_iff (n := 1) (w := a) (v := v) (y := y)).mp m
  rw [System.wordMap,System.wordMap,System.step,← difference]
  apply (projection_le _ _).trans
  rw [show tiny.digit (a 0)-(tiny.digit (a 0)+tiny.b⁻¹*tiny.code x) =
    -(tiny.b⁻¹*tiny.code x) by abel,norm_neg]
  exact tail x

theorem strip (p : a ∈ hit v y univ 1) (q : b ∈ hit v y univ 1) :
    |project v (tiny.digit (a 0)) - project v (tiny.digit (b 0))| ≤ 17/124 := by
  rw [abs_le]
  constructor <;> linarith [(abs_le.mp (close (a := a) (y := y) (v := v) p)).1,(abs_le.mp (close (a := a) (y := y) (v := v) p)).2,
    (abs_le.mp (close (a := b) (y := y) (v := v) q)).1,(abs_le.mp (close (a := b) (y := y) (v := v) q)).2]

end SliceOscillations.Strips.Tail
