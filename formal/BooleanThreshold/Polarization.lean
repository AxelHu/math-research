import BooleanThreshold.Dynamics

/-! Exact polarization before normalization. Only proper nonempty traces
appear. This keeps the comparison valid for arbitrary nonnegative weights,
including restrictions of the infinite comparison intensity. -/

noncomputable section
namespace BooleanThreshold

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {μ ν : Weights ι} {p q t : ℝ} {A : Finset ι}

def weightedRow (μ ν : Weights ι) (t : ℝ) (A X : Finset ι) : ℝ :=
  (μ X + t * ν X) * active A X

def discrepancy (μ ν : Weights ι) (p q t : ℝ) (A : Finset ι) : ℝ :=
  excess μ p A - t * excess ν q A

theorem polarization_loss (μ ν : Weights ι) (p q t : ℝ) (A : Finset ι) :
    loss μ μ A - t^2 * loss ν ν A =
      (partialMass μ A + t * partialMass ν A) * discrepancy μ ν p q t A -
        ∑ X, weightedRow μ ν t A X * discrepancy μ ν p q t (A ∩ X) := by
  calc
    _ = loss μ μ A - t * loss μ ν A + t * loss ν μ A - t^2 * loss ν ν A := by
      rw [loss_comm μ ν]
      ring
    _ = _ := by
      rw [loss_row μ μ p, loss_row μ ν q, loss_row ν μ p, loss_row ν ν q]
      unfold partialMass expect
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun X _ => ?_
      unfold weightedRow discrepancy
      ring

theorem polarization (μ ν : Weights ι) (p q t : ℝ) (A : Finset ι) :
    2 * (advance μ p A - (t * excess ν q A - t^2 * loss ν ν A / 2)) =
      (2 - partialMass μ A - t * partialMass ν A) * discrepancy μ ν p q t A +
        ∑ X, weightedRow μ ν t A X * discrepancy μ ν p q t (A ∩ X) := by
  have e := polarization_loss μ ν p q t A
  unfold advance discrepancy at *
  linarith only [e]

theorem row_nonpos (hμ : ∀ X, 0 ≤ μ X) (hν : ∀ X, 0 ≤ ν X)
    (ht : 0 ≤ t) (h : ∀ B ⊆ A, B.Nonempty → excess μ p B ≤ t * excess ν q B)
    (X : Finset ι) :
    weightedRow μ ν t A X * discrepancy μ ν p q t (A ∩ X) ≤ 0 := by
  by_cases he : A ∩ X = ∅
  · simp [weightedRow, active, he]
  · have hrow : 0 ≤ weightedRow μ ν t A X :=
      mul_nonneg (add_nonneg (hμ X) (mul_nonneg ht (hν X))) (active_bounds A X).1
    exact mul_nonpos_of_nonneg_of_nonpos hrow
      (sub_nonpos.mpr (h _ inter_subset_left (nonempty_iff_ne_empty.mpr he)))

theorem upper_by_top (hμ : ∀ X, 0 ≤ μ X) (hν : ∀ X, 0 ≤ ν X)
    (ht : 0 ≤ t) (h : ∀ B ⊆ A, B.Nonempty → excess μ p B ≤ t * excess ν q B) :
    2 * (advance μ p A - (t * excess ν q A - t^2 * loss ν ν A / 2)) ≤
      (2 - partialMass μ A - t * partialMass ν A) * discrepancy μ ν p q t A := by
  rw [polarization]
  exact add_le_of_nonpos_right (Finset.sum_nonpos fun X _ => row_nonpos hμ hν ht h X)

theorem advance_le (hμ : ∀ X, 0 ≤ μ X) (hν : ∀ X, 0 ≤ ν X)
    (mμ : partialMass μ A ≤ 1) (mν : partialMass ν A ≤ 1)
    (ha : A.Nonempty) (h : ∀ B ⊆ A, B.Nonempty → excess μ p B ≤ excess ν q B) :
    advance μ p A ≤ advance ν q A := by
  have hh : ∀ B ⊆ A, B.Nonempty → excess μ p B ≤ 1 * excess ν q B := by
    simpa only [one_mul] using h
  have hu := upper_by_top hμ hν (by norm_num : (0:ℝ) ≤ 1) hh
  have hd : discrepancy μ ν p q 1 A ≤ 0 :=
    sub_nonpos.mpr (hh A (Finset.Subset.refl A) ha)
  have hneg := mul_nonpos_of_nonneg_of_nonpos
    (by linarith : 0 ≤ 2 - partialMass μ A - 1 * partialMass ν A) hd
  have hfinal := hu.trans hneg
  unfold advance at *
  linarith only [hfinal]

theorem partial_le_total (hμ : ∀ X, 0 ≤ μ X) (A : Finset ι) :
    partialMass μ A ≤ ∑ X, μ X := by
  apply (partial_le_hit hμ A).trans
  refine Finset.sum_le_sum fun X _ => mul_le_of_le_one_right (hμ X) ?_
  unfold hit
  split <;> norm_num

theorem comparison (hμ : ∀ X, 0 ≤ μ X) (hν : ∀ X, 0 ≤ ν X)
    (mμ : ∑ X, μ X ≤ 1) (mν : ∑ X, ν X ≤ 1)
    (ha : A.Nonempty) (h : ∀ B ⊆ A, B.Nonempty → excess μ p B ≤ excess ν q B) :
    advance μ p A ≤ advance ν q A :=
  advance_le hμ hν ((partial_le_total hμ A).trans mμ)
    ((partial_le_total hν A).trans mν) ha h

end BooleanThreshold
