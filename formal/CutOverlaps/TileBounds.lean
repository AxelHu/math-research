import CutOverlaps.SpatialCells
import CutOverlaps.AngleLoss

/-! An explicit polynomial bound for the cost of rounding a
dyadic diameter to a whole number of derivative cells. -/

noncomputable section
namespace CutOverlaps.Angles
open Phase Components Grid

def extent (C t : ℝ) := ⌈C / tolerance t⌉₊

theorem extent_lower (C t : ℝ) : C / tolerance t ≤ extent C t := Nat.le_ceil _

theorem extent_mesh (C t : ℝ) : C ≤ extent C t * tolerance t :=
  (div_le_iff₀ (tolerance_pos t)).mp (extent_lower C t)

theorem extent_upper {C t : ℝ} (nn : 0 ≤ C) (pos : 0 ≤ t) :
    (2*(extent C t:ℝ)+1) * tolerance t ≤ 2*C+3 := by
  have p := tolerance_pos t
  have le : tolerance t ≤ 1 :=
    (tolerance_anti pos).trans_eq (by simp [tolerance])
  have ceil : (extent C t:ℝ) < C / tolerance t + 1 :=
    Nat.ceil_lt_add_one (div_nonneg nn p.le)
  have h := mul_le_mul_of_nonneg_right ceil.le p.le
  rw [add_mul,div_mul_cancel₀ _ p.ne'] at h
  linarith only [le,h]

theorem tolerance_power (p : ℕ) (t : ℝ) : tolerance (p*t) = tolerance t ^ p := by
  rw [mul_comm,tolerance,tolerance,←neg_mul,Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),
    Real.rpow_natCast]

theorem box_price (K : Type*) [Fintype K] {C t : ℝ} (nn : 0 ≤ C) (pos : 0 ≤ t) :
    boxes K (extent C t) * tolerance (Fintype.card K*t) ≤ (2*C+3)^Fintype.card K := by
  rw [tolerance_power,boxes]
  push_cast
  rw [←mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg (by positivity) (tolerance_pos t).le)
    (extent_upper nn pos) _

end CutOverlaps.Angles
