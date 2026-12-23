import CutOverlaps.ClockPacketPhysical
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
open Filter Cells Angles Dictionary TestGeometry
namespace DistinctPressure.PacketGain.Clock

open intervalIntegral

def primitive (r : ℝ) (g : ℝ → ℝ) (x : ℝ) := ∫ z in x..x+r, g z

variable {r : ℝ} {g : ℝ → ℝ} (t : Test r g)
include t

theorem Test.bound_p (x : ℝ) : |primitive r g x| ≤ 2*r := by
  have h := norm_integral_le_of_norm_le_const (a := x) (b := x+r)
    (f := g) (C := 2) (fun z _ => (Real.norm_eq_abs _).le.trans (t.bound z))
  rwa [Real.norm_eq_abs,add_sub_cancel_left,abs_of_pos t.pos] at h

theorem Test.difference (x y : ℝ) :
    primitive r g y - primitive r g x = ∫ z in x..y, delta r g z := by
  unfold primitive delta
  have ct : Continuous (fun z => g (z+r)) := t.continuous.comp (continuous_id.add_const r)
  rw [intervalIntegral.integral_sub (ct.intervalIntegrable x y)
      (t.continuous.intervalIntegrable _ _),integral_comp_add_right]
  have a := integral_add_adjacent_intervals (t.continuous.intervalIntegrable x (x+r))
    (t.continuous.intervalIntegrable (x+r) (y+r)) (μ := volume)
  have b := integral_add_adjacent_intervals (t.continuous.intervalIntegrable x y)
    (t.continuous.intervalIntegrable y (y+r)) (μ := volume)
  linarith only [a,b]

theorem Test.remainder (x y : ℝ) :
    |primitive r g x - primitive r g y - delta r g x * (x-y)| ≤
      (2*|x-y|/r)*|x-y| := by
  have hc : Continuous (delta r g) :=
    (t.continuous.comp (continuous_id.add_const r)).sub t.continuous
  have h := norm_integral_le_of_norm_le_const (a := y) (b := x)
    (f := fun z => delta r g z - delta r g x) (C := 2*|x-y|/r) (by
      intro z hz
      rw [Real.norm_eq_abs,le_div_iff₀ t.pos]
      refine (t.delta_speed z x).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
      rcases mem_uIoc.mp hz with h|h
      · exact abs_le.mpr ⟨by linarith [h.1,le_abs_self (x-y)],
          by linarith [h.2,abs_nonneg (x-y)]⟩
      exact abs_le.mpr ⟨by linarith [h.1,abs_nonneg (x-y)],
        by linarith [h.2,neg_le_abs (x-y)]⟩)
  rw [intervalIntegral.integral_sub (hc.intervalIntegrable y x) intervalIntegral.intervalIntegrable_const,
    intervalIntegral.integral_const,smul_eq_mul,mul_comm (x-y),←t.difference,Real.norm_eq_abs] at h
  exact h

end DistinctPressure.PacketGain.Clock
