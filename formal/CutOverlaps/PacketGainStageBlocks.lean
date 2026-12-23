import CutOverlaps.PacketGainStageLength
import CutOverlaps.HistoryStageLoad
import CutOverlaps.HistoryStageClasses

/-! Bounds needed when selecting the markers before the sample
length. They are uniform in all separated records and choices. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
namespace DistinctPressure.PacketGain
open Cells Phase Components TestGeometry Pressure Pressure.Interval
open CutOverlaps.History.Cylinder
open scoped Pointwise

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m k c a : ℕ} {B : Type}


namespace Stage
variable {Z : Type} {D W β : ℝ} {b R : ℕ} {o : Source K}

theorem middle_short (d : Piece G) (M : Z → Piece G)
    (scale : ∀ z, Pressure.loss G.family.system.scale (M z).value.val ≤ W*n)
    (cut : (d.length:ℝ) ≤ D*n)
    (budget : W/(-Pressure.bits G.family.system.hi) + D ≤ b) (z : Z) :
    ((M z).join d).length ≤ b*n := by
  have upper : ((M z).length:ℝ) ≤ W/(-Pressure.bits G.family.system.hi)*n := by
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ (neg_pos.mpr G.family.system.bits_hi_neg)).mpr
      ((M z).cost_controls_length.trans (scale z))
  change (M z).length + d.length ≤ _
  apply Nat.cast_le (α := ℝ) |>.mp
  push_cast
  linarith only [upper,cut,mul_le_mul_of_nonneg_right budget (Nat.cast_nonneg n)]

theorem old_short (d : Piece G) (r : Original G o)
    (short : ∀ a, (r.piece a).length ≤ R)
    (copies : (m:ℝ) ≤ β*n)
    (cut : (d.length:ℝ) ≤ D*n)
    (budget : β*R + D ≤ b) (v : Word o.A m) :
    ((r.row v).join d).length ≤ b*n := by
  have old : ((r.row v).length:ℝ) ≤ (m:ℝ)*R := by
    exact_mod_cast r.row_length short v
  change (r.row v).length + d.length ≤ _
  apply Nat.cast_le (α := ℝ) |>.mp
  push_cast
  linarith only [old,cut,mul_le_mul_of_nonneg_right budget (Nat.cast_nonneg n),
    mul_le_mul_of_nonneg_right copies (Nat.cast_nonneg R)]

end Stage
end DistinctPressure.PacketGain
