import CutOverlaps.RelativeBall

/-! The scalar bookkeeping of a false proposal. The error is
small both on the spatial mesh and at the bottom of the testing
window. Both comparisons are necessary. -/

noncomputable section
namespace CutOverlaps.Amplitude

variable {C D e F q u t h : ℝ}

def multiplier (C : ℝ) := 2*C^2
def remainder (C : ℝ) := 1+C^2*(multiplier C)^2
def finalCost (C : ℝ) := C*(remainder C)+C*(C+C^2)+multiplier C

theorem positions (c : 1 ≤ C) (p : 0 ≤ u) (small : e ≤ u) (fine : 2*C*e ≤ u*t)
    (top : F ≤ C*u) (bottom : u*t ≤ C*F) (a : D ≤ F+e) (b : F ≤ D+e)
    (up : D ≤ C*q) (lo : q ≤ C*D) :
    q ≤ multiplier C*u ∧ u*t ≤ multiplier C*q := by
  have nn := zero_le_one.trans c
  constructor
  · have gap : D ≤ (C+1)*u := by linarith only [a,top,small]
    refine (lo.trans (mul_le_mul_of_nonneg_left gap nn)).trans ?_
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right (by unfold multiplier; nlinarith only [c]) p
  have gap : u*t ≤ 2*C*D := by
    linarith only [fine,bottom,mul_le_mul_of_nonneg_left b nn]
  exact gap.trans ((mul_le_mul_of_nonneg_left up (by positivity : 0 ≤ 2*C)).trans_eq
    (by unfold multiplier; ring))

theorem residual_cost (c : 1 ≤ C) (p : 0 ≤ u) (meshes : u ≤ h)
    (positive : 0 ≤ q) (size : q ≤ multiplier C*u) (scale : D ≤ C)
    (small : e ≤ u*h) : e + C*q^2*D ≤ remainder C*u*h := by
  have nn := zero_le_one.trans c
  have square := pow_le_pow_left₀ positive size 2
  have le : q^2 ≤ multiplier C^2*u*h := by
    apply square.trans
    rw [mul_pow,sq u,←mul_assoc]
    exact mul_le_mul_of_nonneg_left meshes (mul_nonneg (sq_nonneg _) p)
  have step := (mul_le_mul_of_nonneg_left scale
    (mul_nonneg nn (sq_nonneg q))).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left le nn) nn)
  exact (add_le_add small step).trans_eq (by unfold remainder; ring)

end CutOverlaps.Amplitude
