import CutOverlaps.ClockPacketTypical

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
open Filter Cells Angles Dictionary TestGeometry
namespace DistinctPressure.PacketGain.Clock

open Phase Components

variable {K : Set unitInterval} {q : Source K} {n A l v : ℕ} {ρ D θ : ℝ}

theorem fine_room {j t : ℕ} (room : j+l ≤ t) : (l:ℝ)*period t ≤ period j := by
  have small : period t ≤ period (j+l) := tolerance_anti (by exact_mod_cast room)
  refine (mul_le_mul_of_nonneg_left small (by positivity : (0:ℝ) ≤ l)).trans ?_
  have high : (l:ℝ) ≤ 2^l := by exact_mod_cast (Nat.lt_two_pow_self (n := l)).le
  have cost := mul_le_mul_of_nonneg_right high (period_pos (j+l)).le
  rw [shift_period (Nat.le_add_left l j),Nat.add_sub_cancel] at cost
  exact cost

def fee (l v n : ℕ) (θ : ℝ) := 3*θ*l*n + three + 2 + θ*(v+2)

variable (band : Typical q l v n θ)
include band

theorem Typical.reliable : Reliable q l (v+l) v (fee l v n θ) := by
  obtain ⟨d,T,price,le,live,B,rare⟩ := band
  have h : 0 ≤ θ := measureReal_nonneg.trans rare
  have hv : v-d-1+1 ≤ v-d := by omega
  have cut : v-d-1 ≤ v := by omega
  have r := B.reliable hv cut (fine_room (t := v+l) (by omega))
  intro F good
  refine (r F good).trans ?_
  have eq : v - (v-d-1) = d+1 := by omega
  rw [eq,Nat.cast_add,Nat.cast_one]
  have small : ((v-d-1:ℕ):ℝ) ≤ v := by exact_mod_cast cut
  have cmp := mul_le_mul rare (show ((v-d-1:ℕ):ℝ)+1 ≤ v+2 by linarith) (by positivity) h
  unfold fee
  linarith only [cmp,price]

theorem Typical.forward {t : ℕ} (big : v+l ≤ t) :
    Reliable q l t v (fee l v n θ) := by
  intro F matchF
  exact band.reliable F fun x y same z hz =>
    (matchF _ _ same z hz).trans (tolerance_anti (by exact_mod_cast big))

theorem Typical.increment (u : ℕ) :
    pointPrice q (u+v) - pointPrice q u ≤ l*q.data.information + fee l v n θ := by
  obtain ⟨d,T,price,le,live,B,rare⟩ := band
  have bill := point_lipschitz q (u+(v-d)) d
  rw [Nat.add_assoc,Nat.sub_add_cancel (by omega)] at bill
  have cmp := mul_le_mul rare (add_le_add (Nat.cast_le (α := ℝ) |>.mpr (Nat.sub_le v d)) (le_refl (2:ℝ)))
    (by positivity) (measureReal_nonneg.trans rare)
  unfold fee
  linarith only [bill,B.increment u,price,cmp]

theorem Typical.unread (N : ℕ) : pointPrice q N ≤
    entropy q.paths univ (location q.model (v+N)) (words q.A l) + fee l N n θ := by
  obtain ⟨d,T,price,le,live,B,rare⟩ := band
  have a := B.reverse_estimate N
  have b := grid_refinement q (show v+N ≤ v+d+N by omega) (words q.A l)
  rw [show v+d+N-(v+N)=d by omega] at b
  have cmp := mul_le_mul_of_nonneg_right rare (show 0 ≤ (N:ℝ)+1 by positivity)
  unfold fee
  linarith only [a,b,cmp,price,measureReal_nonneg.trans rare]

end DistinctPressure.PacketGain.Clock
