import CutOverlaps.ClockPacketDial
import CutOverlaps.PacketGainStageClass

/-! The actual marker and clock occupy a number of public bits
sublinear in n. The auxiliary finite indices may be arbitrary. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
namespace DistinctPressure.PacketGain
open Cells Components TestGeometry Pressure Pressure.Interval
open CutOverlaps.History.Cylinder
open scoped Pointwise

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m k c a : ℕ} {B : Type}

open Filter

namespace Stage
variable {t j : ℕ} {θ C δ : ℝ}

theorem dial_length (G : Generators σ) (f g : σ) (marker : (t:ℝ) ≤ Real.sqrt n)
    (clock : (j:ℝ) ≤ θ*n+C) (z : Clock.Dial t j) :
    ((Clock.dial G f g t j z).length:ℝ) ≤ θ*n+Real.sqrt n+C := by
  rw [Clock.dial_length,Nat.cast_add]
  have cmp : (z.2.val:ℝ) ≤ j := by exact_mod_cast Nat.le_of_lt_succ z.2.isLt
  linarith only [marker,clock,cmp]

theorem dial_count (early : t ≤ n) (late : j ≤ n) :
    count (Clock.Dial t j) ≤ feeStamp n := by
  rw [count_prod]
  simp only [count,feeStamp,Fintype.card_fin,Nat.cast_add,Nat.cast_one,← add_div]
  apply div_le_div_of_nonneg_right _ Pressure.log_two_pos.le
  have one := Real.log_le_log (show (0:ℝ) < t+1 by positivity)
    (add_le_add (Nat.cast_le.mpr early) le_rfl)
  have two := Real.log_le_log (show (0:ℝ) < j+1 by positivity)
    (add_le_add (Nat.cast_le.mpr late) le_rfl)
  linarith only [one,two,Pressure.log_two_pos,Real.log_nonneg
    (show 1 ≤ (n:ℝ)+1 by simp)]

theorem exposed_count (pos : 0 < δ) (I X : Type) [Fintype I] [Nonempty I]
    [Fintype X] [Nonempty X] :
    ∀ᶠ n : ℕ in atTop, ∀ t ≤ n, ∀ j ≤ n, count ((Clock.Dial t j × I) × X) ≤ δ/4*n := by
  have part : 0 < δ/8 := by positivity
  filter_upwards [stamp_small part,negligible part (count I + count X)] with n small ext
  intro t early j late
  rw [count_prod,count_prod]
  linarith only [dial_count early late,small,ext]

end Stage
end DistinctPressure.PacketGain
