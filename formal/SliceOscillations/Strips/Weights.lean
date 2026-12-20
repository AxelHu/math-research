import SliceOscillations.Strips.TwoSteps
import SliceOscillations.Strips.Exclusion
import SliceOscillations.Strips.Third

/-! Six integer weights tuned to an alternating high and medium return at distance three. No assertion that this itinerant pattern is realizable is needed. -/

noncomputable section
set_option maxHeartbeats 420000
set_option maxRecDepth 4096
namespace SliceOscillations.Strips.Weights

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open scoped Classical

def E (v : Circle) := Heavy.edge (Scale.slope v)

def Z (v : Circle) := Medium.zone (Scale.slope v)

def R (v : Circle) := v * spin 1

def P (v : Circle) := v * (spin 1)⁻¹

theorem pr (v : Circle) : P (R v) = v := mul_inv_cancel_right v _

theorem rp (v : Circle) : R (P v) = v := inv_mul_cancel_right v _

theorem sub {v : Circle} (h : E v) : Z v := Medium.edge h

theorem first {v : Circle} (h : Z v) : ¬ Z (R v) := Exclusion.once h

theorem second {v : Circle} (h : Z v) : ¬ Z (R (R v)) := Exclusion.twice h

theorem third {v : Circle} (h : E v) : ¬ E (R (R (R v))) := Third.third h

def D (v : Circle) : ℕ :=
  if E v then 54880000
  else if Z v then 351520000
  else if E (P v) then 7277342800
  else if Z (P v) then 1136153200
  else if E (P (P v)) then 818900992
  else 487703125

theorem range (v : Circle) : 54880000 ≤ D v ∧ D v ≤ 7277342800 := by
  unfold D
  split_ifs <;> decide

theorem open_site {v : Circle} (h : ¬E v) : 351520000 ≤ D v := by
  rw [D,if_neg h]
  split_ifs <;> decide

theorem quiet {v : Circle} (h : ¬Z v) : 487703125 ≤ D v := by
  rw [D,if_neg (mt sub h),if_neg h]
  split_ifs <;> decide

theorem after_heavy {v : Circle} (h : E v) : D (R v) = 7277342800 := by
  have t := first (sub h)
  rw [D,if_neg (mt sub t),if_neg t,pr,if_pos h]

theorem after_medium {v : Circle} (h : ¬E v) (z : Z v) : D (R v) = 1136153200 := by
  have t := first z
  rw [D,if_neg (mt sub t),if_neg t,pr,if_neg h,if_pos z]

theorem two_after_heavy {v : Circle} (h : E v) : D (R (R v)) = 818900992 := by
  have t := second (sub h)
  have q := first (sub h)
  rw [D,if_neg (mt sub t),if_neg t,pr,if_neg (mt sub q),if_neg q,pr,if_pos h]

end SliceOscillations.Strips.Weights
