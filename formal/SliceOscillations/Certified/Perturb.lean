import SliceOscillations.Certified.Dynamics

/-! An exact edge must increase the exponent of four dividing the integer weight. A small multiplicative correction makes every edge strict. -/

noncomputable section
set_option maxHeartbeats 420000
set_option maxRecDepth 4096
namespace SliceOscillations.Certified.Perturb

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches Strips

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

def rank (d : ℕ) := Nat.findGreatest (fun t => 4^t ∣ d) 7

theorem divides (d : ℕ) : 4^rank d ∣ d :=
  Nat.findGreatest_spec (P := fun t => 4^t ∣ d) (m := 0) (by decide) (by simp)

theorem at_most {d : ℕ} (p : 750 ≤ d) (q : d ≤ 7500) : rank d ≤ 6 := by
  have t : rank d ≤ 7 := Nat.findGreatest_le 7
  have u := Nat.le_of_dvd (show 0 < d by omega) (divides d)
  by_contra h
  rw [show rank d = 7 by omega] at u
  norm_num at u
  omega

theorem increase {d e m : ℕ} (p : 750 ≤ d) (q : d ≤ 7500) (h : 4*m*d = 15*e) :
    rank d + 1 ≤ rank e := by
  have a := at_most p q
  apply Nat.le_findGreatest (P := fun t => 4^t ∣ e) (by omega)
  apply Nat.Coprime.dvd_of_dvd_mul_left ((show Nat.Coprime 4 15 by decide).pow_left _)
  rw [← h,pow_succ',mul_assoc]
  exact Nat.mul_dvd_mul_left 4 (dvd_mul_of_dvd_right (divides d) m)

def weight (d : ℕ) := d * (900000 + rank d)

theorem lower {d : ℕ} (p : 750 ≤ d) : 675000000 ≤ weight d :=
  Nat.mul_le_mul p (Nat.le_add_right 900000 _)

theorem upper {d : ℕ} (p : 750 ≤ d) (q : d ≤ 7500) : weight d ≤ 7425000000 := by
  have t : 900000 + rank d ≤ 900006 := Nat.add_le_add_left (at_most p q) _
  exact (Nat.mul_le_mul q t).trans (by decide)

theorem transition {d e m : ℕ}
    (p : 750 ≤ d) (q : d ≤ 7500) (b : e ≤ 7500) (h : 4*m*d ≤ 15*e) :
    4000000 * m * weight d ≤ 14999985 * weight e := by
  rcases h.eq_or_lt with a|a
  · have t := increase p q a
    have r := at_most p q
    have c : 1000000 * (900000+rank d) ≤ 999999 * (900000+rank e) := by omega
    calc
      _ = 4*m*d * (1000000 * (900000 + rank d)) := by unfold weight;ring
      _ ≤ 15*e * (999999 * (900000 + rank e)) := by rw [a];exact Nat.mul_le_mul_left _ c
      _ = _ := by unfold weight;ring
  have r : 900000 + rank d ≤ 900006 := Nat.add_le_add_left (at_most p q) _
  calc
    _ = 1000000 * (4*m*d) * (900000 + rank d) := by unfold weight;ring
    _ ≤ 1000000 * (4*m*d) * 900006 := Nat.mul_le_mul_left _ r
    _ ≤ 14999985 * (e * 900000) := by omega
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))

end SliceOscillations.Certified.Perturb
