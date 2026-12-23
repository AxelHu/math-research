import CutOverlaps.ClockPacketAverage
import CutOverlaps.ClockPacketOriginalScale
import CutOverlaps.HistoryTailCentre
import CutOverlaps.ClockPacketFrequent

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
open Filter Cells Angles Dictionary TestGeometry
namespace DistinctPressure.PacketGain.Clock

open Pressure Pressure.Interval History.Cylinder
open History.Tail (toll toll_nn cost_length)
variable {σ : Type*} [Fintype σ] [Nonempty σ] {G : Generators σ}
    {K : Set unitInterval} {q : Source K} {r : Original G q}
    {f g : σ} {s h m : ℕ} (D : Distortion.Data G.map Line.segment)

theorem cost_ext {A B : Piece G} (e : ∀ z, A.act z = B.act z) : A.cost = B.cost := by
  have h : A.value.val = B.value.val := by
    exact LipEnd.extensional.mpr e
  rw [Piece.cost,Piece.cost,h]

theorem insert (A B V : Piece G) :
    (A.join B).cost + V.cost - toll D ≤ ((A.join V).join B).cost ∧
    ((A.join V).join B).cost ≤ (A.join B).cost + V.cost + 2*toll D := by
  unfold toll
  exact ⟨by linarith only [A.cost_upper D B,A.cost_lower V,(A.join V).cost_lower B],
    by linarith only [A.cost_lower B,A.cost_upper D V,(A.join V).cost_upper D B]⟩

namespace Draw

variable (p : Draw r f g s h)

theorem letter_cost (w : p.Wheel) (t : Fin (h+1)) (ok : w.1.2.val+t.val ≤ h) :
    (r.piece (p.read (p.roll t w))).cost =
      ((((dial G f g s h w.1).join (anchor G f t.val))).join (p.rest w.2)).cost := by
  have e : (w.1.2+t).val = w.1.2.val + t.val := by
    rw [Fin.val_add,Nat.mod_eq_of_lt (by omega)]
  apply cost_ext
  intro z
  rw [read,roll,p.action]
  simp only [dial,Piece.join_act,e]
  have same (y : unitInterval) :
      (anchor G f (w.1.2.val+t.val)).act y =
      (anchor G f w.1.2.val).act ((anchor G f t.val).act y) := by
    change (G.letter f ^ (w.1.2.val+t.val)) • y =
      (G.letter f ^ w.1.2.val) • (G.letter f ^ t.val) • y
    rw [pow_add,mul_smul]
  rw [same]

theorem next_cost (w : p.Wheel) (i j : Fin (h+1)) (ok : w.1.2.val+j.val ≤ h)
    (step : j.val = i.val+1) :
    (r.piece (p.read (p.roll j w))).cost ≤
      (r.piece (p.read (p.roll i w))).cost + (-Pressure.bits G.lo + 2*toll D) := by
  let a := dial G f g s h w.1
  let v := anchor G f 1
  have join : a.join (anchor G f j.val) = (a.join (anchor G f i.val)).join v := by
    rw [Piece.join_assoc]
    unfold v
    congr 1
    apply Piece.same
    · exact step
    change G.letter f ^ j.val = (G.letter f ^ i.val) * G.letter f ^ 1
    rw [step,pow_add]
  rw [p.letter_cost w j ok,p.letter_cost w i (by omega),join]
  have h1 := cost_length v
  change v.cost ≤ ((1:ℕ):ℝ)*_ at h1
  rw [Nat.cast_one,one_mul] at h1
  exact (insert D _ _ v).2.trans (by linarith only [h1])

theorem gain_cost (w : p.Wheel) (t : Fin (h+1)) (ok : w.1.2.val+t.val ≤ h) :
    (r.piece (p.read w)).cost + t.val * (2 * rate G) - toll D ≤
      (r.piece (p.read (p.roll t w))).cost := by
  let a := dial G f g s h w.1
  let v := anchor G f t.val
  have c : (r.piece (p.read w)).cost = (a.join (p.rest w.2)).cost :=
    cost_ext (p.action _ _)
  have up : (t.val:ℝ) * (2*rate G) ≤ v.cost := by
    rw [rate,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    exact v.cost_controls_length
  rw [c,p.letter_cost _ _ ok]
  exact le_trans (sub_le_sub (add_le_add le_rfl up) le_rfl) (insert D a (p.rest w.2) v).1

end Draw

end DistinctPressure.PacketGain.Clock
