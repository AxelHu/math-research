import CutOverlaps.PacketGainMapsPaid

/-! The intermediate comparison has room for every fixed linear
loss, simultaneously at every level of the pressure iteration. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
namespace DistinctPressure.PacketGain
open Cells Components TestGeometry Pressure Pressure.Interval
open CutOverlaps.History.Cylinder
open scoped Pointwise

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m k c a : ℕ} {B : Type}

open Phase Probe Decision Angles Filter

namespace Stage
variable {lo hi N V v R : ℕ} {C M A η T p : ℝ}


theorem nonlinear_room {h : ℝ} (first : 2*(n:ℝ) ≤ h/4) (large : 2 ≤ n) :
    n*n + depth (h/4) ≤ PacketGain.precision (h/2) := by
  have root : (n:ℝ) ≤ Scale.resolution n := by
    rw [Scale.resolution,Real.rpow_natCast]
    exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
  have le : (n:ℝ)*n ≤ Scale.resolution (h/4) := by
    refine (mul_self_le_mul_self (Nat.cast_nonneg _) root).trans ?_
    rw [Scale.resolution,← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [first])
  have pos : 2 ≤ (n:ℝ) := by exact_mod_cast large
  have size : 4 ≤ Scale.resolution (h/4) := by
    have := mul_self_le_mul_self (by norm_num : (0:ℝ)≤2) pos
    linarith only [this,le]
  have eq : Scale.resolution (h/2) = Scale.resolution (h/4)*Scale.resolution (h/4) := by
    rw [Scale.resolution,Scale.resolution,← Real.rpow_add (by norm_num : (0:ℝ)<2)]
    congr 1
    ring
  apply Nat.le_floor
  rw [Nat.cast_add,Nat.cast_mul,eq]
  linarith only [le,depth_le (show 0 ≤ h/4 by linarith only [first,pos]),
    mul_le_mul_of_nonneg_right size (show 0 ≤ Scale.resolution (h/4) by linarith only [size])]

theorem pressure_room (large : 2 ≤ n) (i : ℕ) :
    n*n + depth (Defect.resolution n i / 4) ≤
      PacketGain.precision (Defect.resolution n i / 2) := by
  apply nonlinear_room _ large
  have le := first_window n i
  simp only [Defect.resolution,zero_add,pow_one] at le
  unfold Defect.resolution
  linarith only [le,Nat.cast_nonneg (α := ℝ) n]

end Stage
end DistinctPressure.PacketGain
