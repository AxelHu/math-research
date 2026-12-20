import WeightedSpectrum.AffineClasses
import WeightedSpectrum.AffineMoment

/-! The stopped geometric cost and the tilted probability budget
apply to the very same group of original spellings. -/

noncomputable section
namespace WeightedSpectrum.Affine
open Finset MeasureTheory

theorem cost_cancellation {N W P r K X : ℝ} (hN : 0 ≤ N)
    (hP : 0 ≤ P) (hX : 0 ≤ X)
    (hcard : N ≤ K * W) (hr : 1 ≤ X * r) (htilt : W^16 * r^11 * P ≤ 1) :
    N^16 * P ≤ K^16 * X^11 := by
  calc
    _ ≤ (K*W)^16 * P := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hN hcard _) hP
    _ ≤ (K*W)^16 * P * (X*r)^11 := le_mul_of_one_le_right (by positivity) (one_le_pow₀ hr)
    _ = K^16 * X^11 * (W^16 * r^11 * P) := by ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) htilt

def countBound (t : ℕ) : ℝ := (2*(t : ℝ)+1)^2

theorem countBound_pos (t : ℕ) : 0 < countBound t := by unfold countBound; positivity

namespace System
variable {S : System} {α : ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]

theorem cells_cost (hα : 0 ≤ α) (hβ : α ≤ 1) (test : S.UpperTest α)
    {t : ℕ} {i : ℕ × ℕ} (hi : i ∈ S.groups t) :
    ((S.cells (2^t) i.1 i.2).card : ℝ)^16 * S.groupMass α t i ≤
      (4 * countBound t)^16 * (S.b * (2 : ℝ)^t)^11 := by
  obtain ⟨hu, hv, hr, hb⟩ := S.counts_bounds hi
  have hW := (show (0 : ℝ) ≤ 1 from zero_le_one).trans (S.budget_ge i.1 i.2)
  have hc := S.cells_card (by positivity) hr
  refine cost_cancellation (Nat.cast_nonneg _) (S.groupMass_nonneg hα hβ _ _)
    (by positivity) ?_ hb
    (S.tilted_class hα hβ test _ _)
  have h1 : (i.1 : ℝ) ≤ 2*t := by exact_mod_cast hu
  have h2 : (i.2 : ℝ) ≤ 2*t := by exact_mod_cast hv
  exact hc.trans (mul_le_mul_of_nonneg_right (by
    rw [countBound, sq, ← mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add_left h1 _) (by norm_num))
      (add_le_add_left h2 _) (by positivity) (by positivity)) hW)

theorem Stationary.class_moment (h : S.Stationary α μ) (hα : 0 ≤ α) (hβ : α ≤ 1)
    (test : S.UpperTest α) {t : ℕ} {i : ℕ × ℕ} (hi : i ∈ S.groups t) (D : Finset ℕ) :
    (∑ j ∈ D, root (S.cellMass μ α t i j))^17 ≤
      (4 * countBound t)^16 * (S.b * (2 : ℝ)^t)^11 := by
  let C := S.cells (2^t) i.1 i.2
  let f := S.cellMass μ α t i
  have hpos : ∀ j, 0 ≤ f j := S.cellMass_nonneg hα hβ μ t i
  have he : ∑ j ∈ D, root (f j) = ∑ j ∈ D ∩ C, root (f j) := by
    refine (sum_subset inter_subset_left ?_).symm
    intro j hj hj'
    have hn : j ∉ C := fun hmem => hj' (mem_inter.mpr ⟨hj, hmem⟩)
    rw [show f j = 0 from h.cellMass_zero hn, root_zero]
  rw [show (∑ j ∈ D, root (S.cellMass μ α t i j)) = _ from he]
  refine (root_moment (A := D ∩ C) (P := f) (fun j _ => hpos j)).trans ?_
  refine le_trans ?_ (cells_cost hα hβ test hi)
  exact mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _)
    (Nat.cast_le.mpr (card_le_card inter_subset_right)) _)
    (S.cellMass_sum_le hα hβ μ t i _) (sum_nonneg fun j _ => hpos j) (by positivity)

end System
end WeightedSpectrum.Affine
