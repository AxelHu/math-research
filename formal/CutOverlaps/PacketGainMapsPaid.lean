import CutOverlaps.PacketGainMapsRead

/-! Scalar cost of undoing an outer contraction before the
derivative test. A two-bit margin allows a strict observation
radius and both orderings of any candidate pair. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
namespace DistinctPressure.PacketGain
open Cells Components TestGeometry Pressure Pressure.Interval
open CutOverlaps.History.Cylinder
open scoped Pointwise

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m k c a : ℕ} {B : Type}

open Phase Probe Decision Angles Filter

namespace Stage
variable {lo hi N V v R : ℕ} {C M A η T p : ℝ}


theorem pay_window
    (positive : 0 ≤ C) (cap : C ≤ (2:ℝ)^M)
    (card : (R:ℝ) ≤ (2:ℝ)^p)
    (room : 2+p+M+A+T+hi+N ≤ v) :
    ∃ b : ℝ, (2:ℝ)^A * period v < b ∧
      (2*R:ℝ)*C*b ≤ tolerance T*period hi*period N := by
  have two : (0:ℝ) < 2 := by norm_num
  refine ⟨2^(A+1)*period v,?_,?_⟩
  · have le : (2:ℝ)^A < 2^(A+1) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (lt_add_one _)
    exact mul_lt_mul_of_pos_right le (period_pos v)
  have bound : (2*R:ℝ)*C ≤ (2:ℝ)^(1+p)*2^M := by
    rw [Real.rpow_add two,Real.rpow_one]
    exact mul_le_mul (mul_le_mul_of_nonneg_left card two.le) cap positive (by positivity)
  refine (mul_le_mul_of_nonneg_right bound (mul_nonneg (by positivity) (period_pos v).le)).trans ?_
  unfold period tolerance
  simp only [← Real.rpow_add two]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [room])

theorem pay_narrow (large : 2 ≤ lo)
    (room : T+lo ≤ c*(n:ℝ)) :
    4*period (c*n) ≤ tolerance T ∧ period (c*n) ≤ tolerance T*period lo := by
  have narrow : period (c*n) ≤ tolerance T*period lo := by
    unfold period tolerance
    rw [← Real.rpow_add (by norm_num : (0:ℝ)<2),Nat.cast_mul]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [room])
  have tiny : period lo ≤ (1:ℝ)/4 := by
    refine (show period lo ≤ period 2 from tolerance_anti (Nat.cast_le.mpr large)).trans ?_
    rw [period,tolerance_nat]
    norm_num
  refine ⟨?_,narrow⟩
  have b := narrow.trans (mul_le_mul_of_nonneg_left tiny (tolerance_pos T).le)
  linarith only [b]

end Stage
end DistinctPressure.PacketGain
