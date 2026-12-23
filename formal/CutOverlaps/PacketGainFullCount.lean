import CutOverlaps.PacketGainLongTrial

/-! The number of localization packets can be chosen
deterministically. Fixing a sufficiently long packet first
makes all extra packet costs small simultaneously. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps Filter
namespace DistinctPressure.PacketGain
open Cells Components TestGeometry Pressure Pressure.Interval
open Phase Probe Decision Angles CollisionSum

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m k l j : ℕ} {X D : Type}

namespace LongRow

open Localization
variable {ε θ ζ x p A U : ℝ} {W M B F L R N V : ℕ}

def extra (ε : ℝ) (k : ℕ) := ⌊ε/2*k⌋₊

theorem extra_count (live : 0 < ε) (small : ε ≤ 1)
    (wide : B ≤ ε/4*W) (cost : (M:ℝ)*L ≤ ε/2*W)
    (hn : 0 < n) (positive : 0 < W) (large : 1 ≤ ε/4*k)
    (count : j ≤ M*(L*(n*k))/(W*n)) :
    extra ε k ≤ k ∧ B*k ≤ extra ε k*W ∧ (↑(extra ε k+j:ℕ):ℝ) ≤ ε*k := by
  have hk := Nat.cast_nonneg (α := ℝ) k
  have cap : (extra ε k:ℝ) ≤ ε/2*k := Nat.floor_le (by positivity)
  have low : ε/4*k ≤ extra ε k := by
    unfold extra
    linarith only [large,Nat.lt_floor_add_one (ε/2*k)]
  refine ⟨Nat.cast_le (α := ℝ) |>.mp (cap.trans ?_),?_,?_⟩
  · exact mul_le_of_le_one_left hk (by linarith only [small])
  · apply Nat.cast_le (α := ℝ) |>.mp
    push_cast
    linarith only [mul_le_mul_of_nonneg_right wide hk,
      mul_le_mul_of_nonneg_right low (Nat.cast_nonneg W)]

  have up : (j:ℝ) ≤ ε/2*k := by
    have hn' : (j:ℝ)*(W*n) ≤ M*(L*(n*k:ℝ)) :=
      by exact_mod_cast (Nat.le_div_iff_mul_le (Nat.mul_pos positive hn)).mp count
    apply le_of_mul_le_mul_right _ (show 0 < (W:ℝ)*n by positivity)
    linarith only [hn',mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right cost hk) (Nat.cast_nonneg n)]
  rw [Nat.cast_add]
  linarith only [cap,up]

theorem enough_scale (n k : ℕ) (long : 0 < L) (big : F*W ≤ k) :
    F*(W*n) ≤ L*(n*k) := by
  rw [←Nat.mul_assoc]
  refine (Nat.mul_le_mul_right _ big).trans ?_
  rw [Nat.mul_comm k]
  exact Nat.le_mul_of_pos_left _ long

theorem eventually_many (live : 0 < ε) (B M L : ℕ) :
    ∀ᶠ W : ℕ in atTop, 0 < W ∧ B ≤ ε/4*W ∧ (M:ℝ)*L ≤ ε/2*W := by
  filter_upwards [eventually_gt_atTop 0,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (B/(ε/4))),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ((M:ℝ)*L/(ε/2)))]
    with W pos wide cost
  exact ⟨pos,(div_le_iff₀' (by positivity)).mp wide,(div_le_iff₀' (by positivity)).mp cost⟩

end LongRow
end DistinctPressure.PacketGain
