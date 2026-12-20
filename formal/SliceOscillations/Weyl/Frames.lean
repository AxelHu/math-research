import SliceOscillations.Weyl.Recurrence

/-! The return extends from the current coordinate to the angle and
every coordinate of any fixed finite frame, uniformly on the orbit closure. -/

noncomputable section
set_option maxHeartbeats 420000
set_option maxRecDepth 4096
namespace SliceOscillations.Weyl.Frames

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Paths Tracks

def distAt (d k : ℕ) (p : Space) (i : ℕ) :=
  dist (Tracks.take d (move i p)) (Tracks.take d (move (i+k) p))

def energy (d k : ℕ) (p : Space) (i : ℕ) :=
  ∑ j : Fin d, (p.2 (i+k+j)-p.2 (i+j))^2

theorem bound (d : ℕ) (p : Space) (i : ℕ) {k : ℕ} {ε : ℝ}
    (a : 0 < ε) (h : dist (k • Rotation.shift) 0 < ε/2) :
    distAt d k p i * (2*ε) ≤ ε^2 + energy d k p i := by
  have nn : 0 ≤ energy d k p i := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [← le_div_iff₀ (by positivity : 0 < 2*ε),distAt,Prod.dist_eq]
  apply max_le
  · change dist (turn i p.1) (turn (i+k) p.1) ≤ _
    rw [← turn_add,dist_comm]
    change dist (turn i p.1 + k • Rotation.shift) (turn i p.1) ≤ _
    rw [show dist (turn i p.1 + k • Rotation.shift) (turn i p.1) =
      dist (k • Rotation.shift) 0 by simpa only [add_zero] using
        (dist_add_left (turn i p.1) (k • Rotation.shift) 0)]
    apply h.le.trans
    rw [le_div_iff₀ (by positivity : 0 < 2*ε)]
    nlinarith
  apply (dist_pi_le_iff (by positivity : 0 ≤ (ε^2 + energy d k p i)/(2*ε))).mpr
  intro j
  change dist (p.2 (i+j)) (p.2 (i+k+j)) ≤ _
  rw [dist_comm,Real.dist_eq,le_div_iff₀ (by positivity : 0 < 2*ε)]
  have h' : (p.2 (i+k+j)-p.2 (i+j))^2 ≤ energy d k p i :=
    Finset.single_le_sum (f := fun r : Fin d => (p.2 (i+k+r)-p.2 (i+r))^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  have b := sq_nonneg (|p.2 (i+k+j)-p.2 (i+j)| - ε)
  nlinarith [sq_abs (p.2 (i+k+j)-p.2 (i+j))]

end SliceOscillations.Weyl.Frames
