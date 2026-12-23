import CutOverlaps.ClockPacketClimb

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
open Filter Cells Angles Dictionary TestGeometry
namespace DistinctPressure.PacketGain.Clock

open Components Phase
open scoped Classical

variable {A C a b d l n D m F t v V j r : ℕ} {β θ τ S σ₀ : ℝ}

def entryFee (A d : ℕ) := ((A:ℝ)*2+16)*d+1
def unitFee (A C d a b : ℕ) (β : ℝ) :=
  (A+6:ℝ) + entryFee A d + (3*((C:ℝ)+2))*d + multiplier d (b+a) β * (2*(A:ℝ)+14)

theorem entry_bound (pos : 0 ≤ θ) (size : 1 ≤ S) (one : 1 ≤ θ*S)
    (cap : V ≤ (A:ℝ)*S) (split : V = v+r+F)
    (loss : (r:ℝ) ≤ 3*θ*S) (fund : v ≤ j + ((A:ℝ)+6)*θ*S) (extra : F ≤ θ*S)
    (pr : r ≤ v) (rare : σ₀ ≤ θ) :
    ((V:ℝ)-min ((v-r:ℕ):ℝ) j+4)*d + (1+σ₀*((V:ℝ)+2)*d) ≤
      entryFee A d * θ*S := by
  have nn := mul_nonneg pos (zero_le_one.trans size)
  have plus := mul_nonneg (Nat.cast_nonneg (α := ℝ) A) nn
  have eq : (V:ℝ) = (v:ℝ)+r+F := by exact_mod_cast split
  have diff : (V:ℝ) - min ((v-r:ℕ):ℝ) j + 4 ≤ ((A:ℝ)+14)*θ*S := by
    rw [Nat.cast_sub pr]
    rcases le_total ((v:ℝ)-r) j with left|right
    · rw [min_eq_left left]
      linarith only [loss,one,extra,eq,plus]
    rw [min_eq_right right]
    linarith only [loss,one,extra,eq,fund]
  have second : σ₀*((V:ℝ)+2) ≤ θ*((A:ℝ)+2)*S := by
    apply (mul_le_mul_of_nonneg_right rare (by positivity : (0:ℝ) ≤ (V:ℝ)+2)).trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith only [size,cap]) pos
  unfold entryFee
  linarith only [one,mul_le_mul_of_nonneg_right diff (Nat.cast_nonneg (α := ℝ) d),
    mul_le_mul_of_nonneg_right second (Nat.cast_nonneg (α := ℝ) d)]

theorem levels_bound (pos : 0 ≤ θ)
    (width : 1 ≤ b+a) (bound : (D:ℝ)*((b:ℝ)+a) ≤ ((C:ℝ)+2)*S)
    (pt : 0 < τ) (large : ((C:ℝ)+2)*((a+2)*d+1) ≤ τ/4*(b+a)) :
    D*baseCost d (b+a) a θ ≤ τ/4*S + 3*((C:ℝ)+2)*d*θ*S := by
  have w : (1:ℝ) ≤ (b:ℝ)+a := by exact_mod_cast width
  have x : (D:ℝ)*(((a:ℝ)+2)*d+1) ≤ τ/4*S := by
    apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ)<(C:ℝ)+2)
    linarith only [mul_le_mul_of_nonneg_left large (Nat.cast_nonneg (α := ℝ) D),
      mul_le_mul_of_nonneg_left bound (by positivity : 0 ≤ τ/4)]
  have y : (D:ℝ)*((b:ℝ)+a+2) ≤ 3*((C:ℝ)+2)*S := by
    linarith only [bound,mul_le_mul_of_nonneg_left w (Nat.cast_nonneg (α := ℝ) D)]
  unfold baseCost
  rw [Nat.cast_add]
  linarith only [x,mul_le_mul_of_nonneg_right y (by positivity : 0 ≤ θ*(d:ℝ))]

end DistinctPressure.PacketGain.Clock
