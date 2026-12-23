import CutOverlaps.HistoryBridgePull

/-! Two binned secants suffice to locate the affine part of the
near-identity polynomial. The full comparison at all points is
retained for the high-precision Taylor remainder. -/

noncomputable section
open Set Filter Topology
open scoped Classical
namespace CutOverlaps.History.Scaled
open Jet

variable {n d D : ℕ} {x y z R r K B M a b c h t η : ℝ} {F G H : ℝ → ℝ}
local notation "seg" => Icc (0:ℝ) 1
variable {q δ σ L : ℝ} {u v : ℝ → ℝ}

structure Tag (u v : ℝ → ℝ) (δ : ℝ) : Prop where
  live : 0 < |gap u|
  point : |v 0 - u 0| ≤ δ
  relative : |gap v - gap u| ≤ δ * |gap u|

theorem Tag.ratio (tag : Tag u v δ) (small : δ ≤ 1) : |gap v| ≤ 2 * |gap u| := by
  have tri := abs_sub_le (gap v) (gap u) 0
  rw [sub_zero,sub_zero] at tri
  rw [two_mul]
  exact tri.trans (add_le_add (tag.relative.trans
    (mul_le_of_le_one_left (abs_nonneg _) small)) le_rfl)

theorem rescaled_sec (pos : 0 < |q|) (an : AnalyticOnNhd ℝ H (disk r))
    (ha : |a| ≤ L) (hb : |b| ≤ L) (room : |q| * L ≤ r) :
    ∃ z ∈ disk (|q| * L),
      normalized H q a - normalized H q b = deriv H z * (a-b) := by
  have sub : disk (|q| * L) ⊆ disk r := Icc_subset_Icc (neg_le_neg room) room
  have inside (c : ℝ) (hc : |c| ≤ L) : q*c ∈ disk (|q| * L) := by
    rw [radius,abs_mul]
    exact mul_le_mul_of_nonneg_left hc (abs_nonneg _)
  obtain ⟨z,hz,e⟩ := Jet.secant (an.mono sub).differentiableOn (inside b hb) (inside a ha)
  refine ⟨z,hz,?_⟩
  rw [normalized,normalized,←sub_div,e,div_eq_iff (abs_pos.mp pos)]
  ring

def Fits (H : ℝ → ℝ) (q : ℝ) (u v : ℝ → ℝ) (δ : ℝ) : Prop :=
  ∀ t ∈ seg, |normalized H q (u t)-v t| ≤ δ * |gap u|

theorem first (tag : Tag u v δ) (fit : Fits H q u v δ)
    (pos : 0 < |q|) (an : AnalyticOnNhd ℝ H (disk r))
    (hu : Input u L) (room : |q| * L ≤ r) :
    ∃ z ∈ disk (|q| * L), |deriv H z - 1| ≤ 3*δ := by
  obtain ⟨z,hz,e⟩ := rescaled_sec pos an (hu _ one) (hu _ zero) room
  refine ⟨z,hz,?_⟩
  apply le_of_mul_le_mul_right _ tag.live
  rw [←abs_mul,sub_mul,one_mul,gap,←e]
  have a := abs_le.mp (fit _ one)
  have b := abs_le.mp (fit _ zero)
  have c := abs_le.mp tag.relative
  unfold gap at a b c
  exact abs_le.mpr (by constructor <;> linarith)

end CutOverlaps.History.Scaled
