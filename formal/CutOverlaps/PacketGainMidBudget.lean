import CutOverlaps.PacketGainTuneRestart
import CutOverlaps.HistoryTailBefore

/-! Cardinality of the original target and the short-tail
budget at the actual middle precision. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps Filter
namespace DistinctPressure.PacketGain
open Cells Components TestGeometry Pressure Pressure.Interval
open CutOverlaps.History.Cylinder
open scoped Pointwise

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m k c a : ℕ} {B : Type}

open Phase Probe Decision Angles
namespace Stage
variable {ε θ : ℝ} {L₀ V R₀ N₀ : ℕ} {C : ℝ}
    (D : Distortion.Data G.map Line.segment) (a : Accuracy ε θ)

local notation "Tᵤ" => Scale.Support G.family.system n
local notation "P" => (G.family.system.letters.card:ℝ)
local notation "T" => (Nat.cast ((5+R₀)*n:ℕ) * symbolCost G)

theorem absorbed {X R : ℝ} (le : R ≤ (2:ℝ)^X) :
    R * tolerance X ≤ 1 := by
  rw [tolerance,Real.rpow_neg (by norm_num : (0:ℝ)≤2),←div_eq_mul_inv]
  exact (div_le_one (by positivity)).mpr le

theorem tail_budget (pc : 0 ≤ C) (pos : 0 < L₀) (small : P ≤ a.κ*L₀) (V : ℕ) :
    ∀ᶠ n : ℕ in atTop, Budget D a C 1 (L₀*n) (V*n)
      ⌊(2:ℝ)^(θ*(L₀*n:ℕ))⌋₊ (Fintype.card (Scale.Support G.family.system n)) := by
  have top : Tendsto (fun n : ℕ => L₀*n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n pos) tendsto_id
  filter_upwards [top.eventually (budgets D a pc zero_le_one (V:ℝ))] with n budget
  letI := Scale.support_nonempty G.family.system n
  refine budget _ _ _ Fintype.card_pos ?_ (absorbed (Nat.floor_le (by positivity))) ?_
  · rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (Nat.le_mul_of_pos_left n pos)) (Nat.cast_nonneg _)
  have cap := Localization.actual_cap G n
  apply absorbed
  exact cap.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (by rw [Nat.cast_mul,←mul_assoc]; exact mul_le_mul_of_nonneg_right small (Nat.cast_nonneg _)))

end Stage
end DistinctPressure.PacketGain
