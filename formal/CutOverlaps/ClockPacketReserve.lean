import CutOverlaps.ClockPacketCost

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
open Filter Cells Angles Dictionary TestGeometry
namespace DistinctPressure.PacketGain.Clock

open Components Phase
open scoped Classical

variable {A C a b d l n D m F t v V j r : ℕ} {β θ τ S σ₀ : ℝ}

/-- All prices are compared to the same number S of available sites. -/
structure Reserve (A C a b d m F t : ℕ) (β θ τ S price : ℝ) : Prop where
  size : 1 ≤ S
  positive : 0 < θ
  request : 0 < τ
  one : 1 ≤ θ*S
  extra : F ≤ θ*S
  clocks : m*price ≤ θ*S
  suffix : t*price ≤ τ/4*S
  signal : 0 < β
  unit : β ≤ 1
  width : 1 ≤ b+a
  layers : ((C:ℝ)+2)*((a+2)*d+1) ≤ τ/4*(b+a)
  small : unitFee A C d a b β * θ ≤ τ/2

variable {price : ℝ} (pay : Reserve A C a b d m F t β θ τ S price)
include pay

theorem Reserve.combine {X Y Z H I E E' : ℝ}
    (base : E ≤ ((A:ℝ)+6)*θ*S) (second : E' ≤ ((A:ℝ)+6)*θ*S)
    (low : X ≤ H+E+t*price)
    (root : Y ≤ entryFee A d * θ*S)
    (info : I ≤ θ*S+E'+E+m*price)
    (bound : (D:ℝ)*((b:ℝ)+a) ≤ ((C:ℝ)+2)*S)
    (high : Z ≤ D*baseCost d (b+a) a θ + multiplier d (b+a) β * I) :
    X+Y+Z ≤ H + τ*S := by
  have add := levels_bound pay.positive.le pay.width bound pay.request pay.layers
  have i : I ≤ (2*(A:ℝ)+14)*θ*S := by linarith only [info,pay.clocks,base,second]
  have c := mul_le_mul_of_nonneg_left i (multiplier_nn d (b+a) pay.signal)
  have end' := mul_le_mul_of_nonneg_right pay.small (zero_le_one.trans pay.size)
  unfold unitFee at end'
  linarith only [low,pay.suffix,base,root,high,add,c,end']

end DistinctPressure.PacketGain.Clock
