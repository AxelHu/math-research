import CutOverlaps.PlaceSelectSplitSparse
import CutOverlaps.HistoryTailRare

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}

namespace Split
open Cells DistinctPressure DistinctPressure.PacketGain
variable {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    [Fintype A] {d : Disks.Ground F K D I V i r}
    {a b c δ e t : ℝ} {x y : ℂ}

local notation "run" => RealMultipliers.word φ

variable {s : ℕ} {T R : Test A}

variable {ν : Measure K} [IsProbabilityMeasure ν]

theorem Sparse.lower (h : Sparse d ν δ e) (cap : δ ≤ 2) (ee : 0 ≤ e) (below : δ ≤ b)
    (tiny : 9*period n ≤ c) (u N : ℕ) :
    Tail.Lower ν (bins K (u+N)) (bins K u) (b*N) ((b-δ+2*c)*N+e+n+1) := by
  have nn := (mul_nonneg (by norm_num : (0:ℝ) ≤ 9) (period_pos n).le).trans tiny
  have err : 0 ≤ b*N - (δ*N-e-n) :=
    by linarith only [mul_le_mul_of_nonneg_right below (Nat.cast_nonneg N),ee,
      Nat.cast_nonneg (α := ℝ) n]
  intro E mE
  have price := mul_le_of_le_one_left err
    (show ν.real E ≤ 1 from (measureReal_mono (subset_univ _)).trans_eq probReal_univ)
  have le : δ*N-e-n ≤ 2*(N:ℝ) := by
    linarith only [mul_le_mul_of_nonneg_right cap (Nat.cast_nonneg N),ee,Nat.cast_nonneg (α := ℝ) n]
  rcases le_or_gt 0 (δ*N-e-n) with pos | neg
  · have paid := Tail.lower_rare _ pos ((h.rare u N n pos).trans tiny) E mE
    linarith only [price,paid,mul_le_mul_of_nonneg_left le nn]
  have credit := mul_nonpos_of_nonneg_of_nonpos
    (show 0 ≤ ν.real E from measureReal_nonneg) neg.le
  linarith only [price,credit,entropy_nonneg ν mE (bins K (u+N)) (bins K u),
    mul_nonneg nn (Nat.cast_nonneg (α := ℝ) N)]

end Split

end CutOverlaps.History.Sets
