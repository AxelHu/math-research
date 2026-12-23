import CutOverlaps.ClockPacketRowCharge

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
open Filter Cells Angles Dictionary TestGeometry
namespace DistinctPressure.PacketGain.Clock

open Components Pressure Pressure.Interval History.Cylinder
open History.Tail (toll toll_nn)
variable {σ : Type*} [Fintype σ] [Nonempty σ] {G : Generators σ}
    {K : Set unitInterval} {q : Source K} {r : Original G q}
    {f g : σ} {s h m : ℕ} (D : Distortion.Data G.map Line.segment)

def tick (m : ℕ) : ℕ := ⌈m*(-Pressure.bits G.lo + 3*toll D)+toll D⌉₊

def half (h : ℕ) : Fin (h+1) := ⟨h/2,by omega⟩

namespace Draw
variable (p : Draw r f g s h) {i : Fin (s+1)}
    {w : Word p.Wheel m} (hw : w ∈ p.ready m i)

include hw in
theorem one_tick (P : Piece G) (u t : Fin (h+1)) (end' : t.val ≤ h/2)
    (next : t.val = u.val+1) :
    depth D P r (p.run t w) ≤ depth D P r (p.run u w) + tick D m := by
  let L := -Pressure.bits G.lo + 2*toll D
  have step (a : Fin m) :
      (r.piece (p.run t w a)).cost + -L ≤ (r.piece (p.run u w a)).cost := by
    have b := (p.ready_at hw a).2
    have h' := next_cost D p (w a) u t (by omega) next
    exact add_neg_le_iff_le_add.mpr h'
  have bound : m*(-Pressure.bits G.lo+3*toll D)+toll D ≤ tick D m := Nat.le_ceil _
  have d := longer D P step
  unfold L at d
  linarith only [d,bound]

include hw in
theorem full_sweep (P : Piece G) :
    depth D P r (p.run 0 w) + (m*rate G)*h -
      (m*(rate G + 2*toll D)+toll D) ≤ depth D P r (p.run (half h) w) := by
  have step (a : Fin m) :
      (r.piece (p.run 0 w a)).cost + ((half h).val * (2*rate G)-toll D) ≤
        (r.piece (p.run (half h) w a)).cost := by
    have b := (p.ready_at hw a).2
    have e : p.run 0 w a = p.read (w a) := by simp [run,roll]
    rw [e,←add_sub_assoc]
    exact gain_cost D p (w a) (half h) (by change _ + h/2 ≤ _; omega)
  have lo : (h:ℝ) ≤ 2*((half h).val:ℝ) + 1 :=
    by exact_mod_cast (show h ≤ 2*(half h).val + 1 by unfold half; simp only; omega)
  have b := mul_le_mul_of_nonneg_right lo
    (mul_nonneg (Nat.cast_nonneg m) (rate_pos G).le)
  linarith only [b,longer D P step]

end Draw

end DistinctPressure.PacketGain.Clock
