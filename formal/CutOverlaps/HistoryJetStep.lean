import CutOverlaps.HistoryJetBound
import CutOverlaps.WordDistortion

/-! A common compact invariant set with the original distortion
bounds also has estimates for every normalized real derivative. -/

noncomputable section
open Set Filter Topology
open scoped Classical
namespace CutOverlaps.History.Jet

variable {n : ℕ} {g f : ℝ → ℝ} {x M V v : ℝ}
open MobiusOverlaps.Cuts Components Distortion

variable {A : Type*} {F : A → ℝ → ℝ} {I : Set ℝ} (d : Data F I)
    (an : ∀ i, AnalyticOnNhd ℝ (F i) I)

theorem step {p q r b C V M v : ℝ} (err : |r-p*b| ≤ V*|q|^2)
    (small : |b| ≤ M*|q|) (high : |q| ≤ v) (low : 1 ≤ C*|p|) (nn : 0 ≤ V) :
    |r| ≤ (M + V*C*v)*|p*q| := by
  have add : |r| ≤ |p*b| + V*|q|^2 := by
    have tri := abs_add_le (p*b) (r-p*b)
    rw [add_sub_cancel] at tri
    exact tri.trans (add_le_add le_rfl err)
  rw [add_mul,abs_mul]
  refine add.trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left small (abs_nonneg p)).trans_eq (by ring)
  calc
    _ ≤ V * (v * |q|) :=
      mul_le_mul_of_nonneg_left (by rw [sq]; exact mul_le_mul_of_nonneg_right high (abs_nonneg _)) nn
    _ ≤ V * (v * |q|) * (C * |p|) :=
      le_mul_of_one_le_right (mul_nonneg nn
        (mul_nonneg ((abs_nonneg _).trans high) (abs_nonneg _))) low
    _ = _ := by ring

include d an in
theorem words (n : ℕ) (w : Path A) :
    AnalyticOnNhd ℝ (composeMaps F n w) I := by
  induction n with
  | zero => exact fun _ _ => analyticAt_id
  | succ n ih => exact ih.comp (an _) (d.forward _)

def total (d : Data F I) (L : ℝ) (m : ℕ) :=
  1 + L * ∑ i ∈ Finset.range m, d.ρ^i

theorem total_next (L : ℝ) (m : ℕ) :
    total d L (m+1) = total d L m + L*d.ρ^m := by
  rw [total,total,Finset.sum_range_succ,mul_add,add_assoc]

theorem total_le (L : ℝ) (pos : 0 ≤ L) (m : ℕ) :
    total d L m ≤ 1 + L * (1-d.ρ)⁻¹ := by
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ pos)
  rw [←one_div,le_div_iff₀ (sub_pos.mpr d.small.2),←neg_sub,mul_neg,geom_sum_mul]
  linarith only [pow_nonneg d.small.1.le m]

end CutOverlaps.History.Jet
