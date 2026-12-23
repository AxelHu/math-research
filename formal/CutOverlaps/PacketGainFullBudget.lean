import CutOverlaps.PacketGainFullCount
import CutOverlaps.PacketGainMidBudget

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

variable {C : ℝ} (d : Distortion.Data G.map Line.segment) (a : Accuracy ε θ)

def Fits (C : ℝ) (V L m : ℕ) :=
  ∀ r : ℕ, 0 < r → (r:ℝ) ≤ (2:ℝ)^((G.family.system.letters.card:ℝ)*m) →
    Budget d a C 1 (L*m) (V*L*m) ⌊(2:ℝ)^(θ*(L*m:ℕ))⌋₊ r

theorem fits (pc : 0 ≤ C) (pos : 0 < L)
    (cap : (G.family.system.letters.card:ℝ) ≤ a.κ*L) (V : ℕ) :
    ∀ᶠ m : ℕ in atTop, Fits d a C V L m := by
  have top : Tendsto (fun m : ℕ => L*m) atTop atTop :=
    tendsto_atTop_mono (fun m => Nat.le_mul_of_pos_left m pos) tendsto_id
  filter_upwards [top.eventually (budgets d a pc zero_le_one (V:ℝ))] with m ok
  intro r positive low
  refine ok _ _ _ positive ?_ (Stage.absorbed (Nat.floor_le (by positivity))) ?_
  · rw [Nat.mul_assoc,Nat.cast_mul]
  apply Stage.absorbed
  refine low.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
  rw [Nat.cast_mul,←mul_assoc]
  exact mul_le_mul_of_nonneg_right cap (Nat.cast_nonneg _)

theorem precision_choice (G : Generators σ) (a : Accuracy ε θ) :
    ∃ L : ℕ, 0 < L ∧ (G.family.system.letters.card:ℝ) ≤ a.κ*L := by
  obtain ⟨L,h⟩ := exists_nat_gt (G.family.system.letters.card/a.κ)
  refine ⟨L+1,Nat.succ_pos _,(div_le_iff₀' a.room).mp ?_⟩
  exact h.le.trans (Nat.cast_le.mpr (Nat.le_succ L))

end LongRow
end DistinctPressure.PacketGain
