import CutOverlaps.ClockPacketTransport

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
open Filter Cells Angles Dictionary TestGeometry
namespace DistinctPressure.PacketGain.Clock

variable {r a K u d e M : ℝ} {g V F : ℝ → ℝ}

/-- A tolerance measured in units of the map separation. -/
def bill (K : ℝ) := 4 + 12*K^2 + 54*K^3

theorem bill_pos (hk : 1 ≤ K) : 0 < bill K := by
  have := zero_lt_one.trans_le hk
  unfold bill
  positivity

structure Fit (K u a r : ℝ) : Prop where
  pos : 0 < u
  small : u ≤ 1
  fine : r ≤ u
  ratio : 1 ≤ u*a*r
  unit : 1 ≤ K

theorem Fit.sum {z : ℝ} (b : Fit K u a r) (pa : 0 < a) (pr : 0 < r)
    (nz : 0 ≤ z) (n : a*z ≤ 3*K) :
    K*a*((2*z/r)*z) + K*a*z*(2*r) + 4*(K*a*z*z) + K*(2*z/r) ≤
      (bill K - 4)*u := by
  have pu := b.pos
  have hk := b.unit
  have kp := zero_lt_one.trans_le hk
  have one : r ≤ 1 := b.fine.trans b.small
  have speed : z/r ≤ 3*K*u := by
    rw [div_le_iff₀ pr]
    apply le_of_mul_le_mul_left _ pa
    refine n.trans ?_
    have m := le_mul_of_one_le_right (by positivity : 0 ≤ 3*K) b.ratio
    linarith only [m]
  have close : z ≤ 3*K*u := ((div_le_iff₀ pr).mp speed).trans
    (mul_le_of_le_one_right (by positivity) one)
  have h := mul_le_mul (mul_le_mul_of_nonneg_left n kp.le) speed (by positivity) (by positivity)
  have j := mul_le_mul (mul_le_mul_of_nonneg_left n kp.le) close nz (by positivity)
  have i := mul_le_mul (mul_le_mul_of_nonneg_left n kp.le) b.fine pr.le (by positivity)
  rw [mul_div_assoc]
  unfold bill
  linarith only [h,i,j,mul_le_mul_of_nonneg_left speed kp.le]

theorem compatible (t : Test r g) (s : Scale K a F V) (fit : Fit K u a r)
    {x y : ℝ} (hx : x ∈ Line.segment) (hy : y ∈ Line.segment) (hd : |d| ≤ K) (he : |e| ≤ K)
    (near : |F x + d - (F y + e)| ≤ u) :
    |trial r g V d x - trial r g V e y| ≤ bill K*u := by
  have small : a*|x-y| ≤ 3*K := by
    refine (s.inverse x hx y hy).trans (abs_le.mpr ⟨?_,?_⟩)
    · linarith only [(abs_le.mp near).1,(abs_le.mp hd).2,(abs_le.mp he).1,fit.small,s.big]
    · linarith only [(abs_le.mp near).2,(abs_le.mp hd).1,(abs_le.mp he).2,fit.small,s.big]
  have A := (trial_error (d := d) t s hx hy he).trans (fit.sum s.pos t.pos (abs_nonneg _) small)
  have B := mul_le_mul (t.delta_bound x) near (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 4)
  rw [←abs_mul] at B
  have T := abs_sub_le (trial r g V d x - trial r g V e y)
    (delta r g x * (F x + d - (F y + e))) 0
  rw [sub_zero,sub_zero] at T
  linarith only [A,B,T]

end DistinctPressure.PacketGain.Clock
