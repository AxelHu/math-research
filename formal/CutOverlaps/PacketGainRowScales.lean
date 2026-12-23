import CutOverlaps.PacketGainRowGrid

/-! A two-unit buffer in the logarithm of the grid depth covers
both the phase safety radius and the accumulated inverse loss. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
namespace DistinctPressure.PacketGain
open Cells Phase Line

variable {K : Set unitInterval} (q : Source K)

open Components

theorem four_depth {t : ℝ} (h : 2 ≤ t) : 4 ≤ depth t := by
  have k : 2 ≤ ⌈t⌉₊ := by exact_mod_cast h.trans (Nat.le_ceil t)
  exact Nat.pow_le_pow_right (by decide : 0 < 2) k

theorem quadruple {a b : ℝ} (ha : 0 ≤ a) (gap : a+2 ≤ b) : 4 * depth a ≤ depth b := by
  have h := gap.trans (Nat.le_ceil b)
  have k : 2 ≤ ⌈b⌉₊ := by exact_mod_cast (show (2:ℝ) ≤ ⌈b⌉₊ by linarith only [ha,h])
  have l : ⌈a⌉₊ ≤ ⌈b⌉₊ - 2 := Nat.ceil_le.mpr (by
    rw [Nat.cast_sub k,Nat.cast_ofNat]
    linarith only [h])
  have e := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2+⌈a⌉₊ ≤ ⌈b⌉₊ by omega)
  rw [pow_add] at e
  exact e

theorem pay_inverse {a w : ℝ} (ha : 2 ≤ a) (gap : a+2 ≤ w)
    {p : ℕ} (cost : p ≤ depth a) :
    (2:ℝ)^p * period (depth w) ≤ radius (depth a) := by
  have big := four_depth ha
  have mul := quadruple (by linarith only [ha]) gap
  have le : 2 * depth a + 1 + p ≤ depth w := by omega
  have low : period (2 * depth a + 1) ≤ radius (depth a) := by
    have e := next_small big
    rw [Phase.finer (2 * depth a)] at e
    linarith only [e]
  rw [period,tolerance_cost]
  refine (tolerance_anti ?_).trans low
  exact le_sub_iff_add_le.mpr (by exact_mod_cast le)

theorem pay_forward {v b : ℝ} (hv : 2 ≤ v) (gap : v+2 ≤ b) :
    period (depth b) ≤ radius (depth v) := by
  simpa only [pow_zero,one_mul] using pay_inverse hv gap (Nat.zero_le _)

theorem pay_coarse {w x : ℝ} (hw : 2 ≤ w) (gap : w+2 ≤ x)
    {k : ℕ} (count : k ≤ depth w) :
    k * tolerance (Scale.resolution x) ≤ period (depth w+1) := by
  have bound : ((2 * depth w : ℕ):ℝ) ≤ Scale.resolution x := by
    have le := Scale.resolution_mono gap
    have t := depth_le (by linarith only [hw] : 0 ≤ w)
    rw [Scale.resolution,Real.rpow_add (by norm_num : (0:ℝ) < 2),
      Real.rpow_two] at le
    rw [Nat.cast_mul,Nat.cast_ofNat]
    unfold Scale.resolution at *
    linarith only [le,t]
  have cap := (tolerance_anti bound).trans (next_small (four_depth hw))
  refine (mul_le_mul (Nat.cast_le.mpr count) cap (tolerance_pos _).le
    (Nat.cast_nonneg _)).trans ?_
  have e := period_eq (show 0 < depth w by unfold depth; positivity)
  have p := Phase.finer (depth w)
  linarith only [e,p,period_pos (depth w)]

end DistinctPressure.PacketGain
