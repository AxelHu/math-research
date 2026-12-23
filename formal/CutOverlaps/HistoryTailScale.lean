import CutOverlaps.HistoryTailLists
import CutOverlaps.PacketGainStageScale
import CutOverlaps.TestScale

/-! The inverse charge includes the fixed distortion of the original system.
Its subadditivity keeps track of the loss at every restart. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts DistinctPressure
open DistinctPressure.PacketGain Pressure Pressure.Interval
open scoped Classical
namespace CutOverlaps.History.Tail
open Cells Components Phase

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m k l : ℕ} {a b c d e t : ℝ}
    {D : Distortion.Data G.map Line.segment}

def toll (D : Distortion.Data G.map Line.segment) := Pressure.bits D.maximum

omit [Fintype σ] [Nonempty σ] in
theorem toll_nn (D : Distortion.Data G.map Line.segment) : 0 ≤ toll D :=
  Pressure.bits_one.symm.le.trans (Pressure.bits_le zero_lt_one D.large)

def charge (D : Distortion.Data G.map Line.segment) (U : Piece G) := U.cost + toll D

theorem cost_nn (U : Piece G) : 0 ≤ U.cost :=
  (mul_nonneg (Nat.cast_nonneg _) (neg_nonneg.mpr G.family.system.bits_hi_neg.le)).trans
    U.cost_controls_length

theorem charge_nn (D : Distortion.Data G.map Line.segment) (U : Piece G) : 0 ≤ charge D U :=
  add_nonneg (cost_nn U) (toll_nn D)

theorem cost_le_charge (D : Distortion.Data G.map Line.segment) (U : Piece G) :
    U.cost ≤ charge D U := le_add_of_nonneg_right (toll_nn D)

theorem empty_cost (G : Generators σ) : (Piece.empty G).cost = 0 := by
  change -Pressure.bits (G.family.system.scale 1) = 0
  rw [G.family.system.unit_scale,Pressure.bits_one,neg_zero]

theorem charge_join (D : Distortion.Data G.map Line.segment) (U V : Piece G) :
    charge D (U.join V) ≤ charge D U + charge D V := by
  unfold charge toll
  linarith only [Piece.cost_upper D U V]

theorem tol_cost (U : Piece G) : tolerance U.cost = LipEnd.scale U.value.val := by
  rw [tolerance,Piece.cost,Pressure.loss,neg_neg,pow_bits (G.family.system.scale_pos U.value.property)]
  rfl

theorem inverse (D : Distortion.Data G.map Line.segment) (U : Piece G) (x y : unitInterval) :
    tolerance (charge D U) * dist x y ≤ dist (U.act x) (U.act y) := by
  rw [tolerance,Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),inv_mul_le_iff₀ (by positivity)]
  exact word_scale D U.value.property x y

theorem forward (U : Piece G) (x y : unitInterval) :
    dist (U.act x) (U.act y) ≤ tolerance U.cost * dist x y := by
  rw [tol_cost]
  exact LipEnd.dist_le _ _ _

theorem span (U : Piece G) (x y : unitInterval) :
    dist (U.act x) (U.act y) ≤ tolerance U.cost := by
  refine (forward U x y).trans (mul_le_of_le_one_right (tolerance_pos _).le ?_)
  rw [Subtype.dist_eq,Real.dist_eq]
  exact abs_sub_le_iff.mpr ⟨(sub_le_self _ y.property.1).trans x.property.2,
    (sub_le_self _ x.property.1).trans y.property.2⟩

theorem act_continuous (U : Piece G) : Continuous U.act :=
  (show LipschitzWith ⟨LipEnd.scale U.value.val,LipEnd.scale_nonneg _⟩ U.act from
    LipschitzWith.of_dist_le_mul (LipEnd.dist_le _)).continuous

end CutOverlaps.History.Tail
