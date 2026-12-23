import CutOverlaps.PacketGainSampleGeometry

/-! Choosing a linear length by rounding up only costs one letter.
This same clock works for every row length and report precision. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
namespace DistinctPressure.PacketGain
open Cells Components TestGeometry Pressure Pressure.Interval
open CutOverlaps.History.Cylinder
open scoped Pointwise

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m k c a : ℕ} {B : Type}

open Filter
namespace Stage


def portion (θ : ℝ) (n : ℕ) := ⌈θ*n⌉₊

variable {θ : ℝ}

theorem portion_le (small : θ ≤ 1) (n : ℕ) : portion θ n ≤ n :=
  Nat.ceil_le.mpr (mul_le_of_le_one_left (Nat.cast_nonneg n) small)

theorem portion_size (nn : 0 ≤ θ) (n : ℕ) : (portion θ n:ℝ) ≤ θ*n+1 :=
  (Nat.ceil_lt_add_one (mul_nonneg nn (Nat.cast_nonneg _))).le

theorem portion_ratio (positive : 0 < θ) :
    ∃ J : ℕ, ∀ n, n ≤ J*portion θ n := by
  obtain ⟨J,large⟩ := exists_nat_ge (1/θ)
  have good := (div_le_iff₀ positive).mp large
  refine ⟨J,fun n => ?_⟩
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [Nat.cast_mul]
  change _ ≤ J*(⌈θ*n⌉₊:ℝ)
  exact (le_mul_of_one_le_left (Nat.cast_nonneg n) good).trans
    ((mul_assoc _ _ _).le.trans (mul_le_mul_of_nonneg_left (Nat.le_ceil _) (Nat.cast_nonneg J)))

theorem portion_tendsto (positive : 0 < θ) : Tendsto (portion θ) atTop atTop := by
  obtain ⟨J,ratio⟩ := portion_ratio positive
  refine tendsto_atTop.2 fun m => ?_
  filter_upwards [eventually_gt_atTop (J*m)] with n large
  by_contra! low
  exact (not_le_of_gt large) ((ratio n).trans (Nat.mul_le_mul_left J low.le))

theorem portion_growth (positive : 0 < θ) :
    ∃ J : ℕ, ∀ᶠ n in atTop, n ≤ J*portion θ n := by
  obtain ⟨J,ratio⟩ := portion_ratio positive
  exact ⟨J,Eventually.of_forall ratio⟩

end Stage
end DistinctPressure.PacketGain
