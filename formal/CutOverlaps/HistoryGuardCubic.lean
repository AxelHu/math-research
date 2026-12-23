import CutOverlaps.HistoryGuardPower

/-! Three nested affine charges cost at most a cubic polynomial in
the row length times the resolution at 2x. -/

noncomputable section
open Set Filter Topology DistinctPressure DistinctPressure.PacketGain
namespace CutOverlaps.History.Trial
open Components Phase

namespace GuardPower

def fee (a C M p : ℕ) := a+1+C*(a+1)*(M*(C*(a+1)*(a+p+3)))

theorem raw {a C M p n r : ℕ} {y : ℝ}
    (pos : 1 ≤ r) (first : n ≤ r) (large : 1 ≤ y) :
    (↑(a*r+(C*(a*r+1)*(M*(C*(a*r+1)*(a*r+index p n y)))+1):ℕ):ℝ) ≤
      fee a C M p*(r:ℝ)^3*y := by
  have one : (1:ℝ) ≤ r := by exact_mod_cast pos
  have live := zero_lt_one.trans_le large
  have nle : (n:ℝ) ≤ r := Nat.cast_le.mpr first
  have yr := le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) r) large
  have ry := le_mul_of_one_le_left live.le one
  have low : (a:ℝ)*r+1 ≤ (a+1:ℝ)*r := by
    linarith only [one]
  have guard : (a:ℝ)*r+(index p n y:ℝ) ≤ (a+p+3:ℝ)*(r*y) := by
    unfold index
    push_cast
    linarith only [Nat.ceil_lt_add_one live.le,large,ry,
      mul_le_mul_of_nonneg_left yr (Nat.cast_nonneg (α := ℝ) a),
      mul_le_mul_of_nonneg_left (nle.trans yr) (Nat.cast_nonneg (α := ℝ) p)]
  have cube : (r:ℝ) ≤ (r:ℝ)^3*y := by
    have less : (r:ℝ)^1 ≤ (r:ℝ)^3 := pow_le_pow_right₀ one (by decide)
    rw [pow_one] at less
    exact less.trans (le_mul_of_one_le_right (by positivity) large)
  unfold fee
  push_cast
  rw [←add_assoc,add_right_comm]
  calc
    _ ≤ ((a+1:ℝ)*((r:ℝ)^3*y)) +
        C*((a+1:ℝ)*r)*(M*(C*((a+1:ℝ)*r)*((a+p+3:ℝ)*(r*y)))) := by
      apply add_le_add
      · exact low.trans (mul_le_mul_of_nonneg_left cube (by positivity))
      · gcongr
    _ = _ := by ring

theorem early {a C J k r : ℕ} (pos : 1 ≤ r) (small : k ≤ r) :
    k+C*(a*r+J) ≤ (1+C*(a+J))*r := by
  rw [add_mul,one_mul,mul_assoc,add_mul]
  exact Nat.add_le_add small (Nat.mul_le_mul_left C
    (Nat.add_le_add_left (Nat.le_mul_of_pos_right _ pos) _))

end GuardPower

end CutOverlaps.History.Trial
