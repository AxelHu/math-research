import CutOverlaps.FrameBoundary

/-! A physical level count after discarding the deterministic
boundary loss and charging the true-source entropy excess. -/

noncomputable section
open Finset
open scoped Classical
namespace CutOverlaps.Dictionary.Frames

open MeasureTheory Real Cells
variable {E L K : Type*} [Fintype K] {m : ℕ}
    (w : Frames E L K m) (p : Fin m → Law E) (θ : K → Fin 3)
    (η : ℝ) (D s t : ℕ) (x : Samples p)

def levelCount (T : ℕ) := ∑ u ∈ range T, w.hit p θ η u x

def buffer (m D : ℕ) : ℝ := ((m:ℝ)+2)*D

theorem displaced {η : ℝ} (pos : 0 < η) (sd : s ≤ D) (T : ℕ) :
    w.levelCount p θ η x T ≤ buffer m D + ∑ t ∈ range T, w.shifted p θ η D s t x := by
  have ext : w.levelCount p θ η x T ≤ w.levelCount p θ η x (s+T) :=
    sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_add_left _ _))
      (fun t _ _ => (w.hit_unit p θ η t x).1)
  have small : w.levelCount p θ η x s ≤ s :=
    (sum_le_sum fun i _ => (w.hit_unit p θ η i x).2).trans_eq (by simp)
  have gap : ∑ t ∈ range T, w.hit p θ η (s+t) x ≤
      ∑ t ∈ range T, (w.shifted p θ η D s t x + w.boundary p D t x) :=
    sum_le_sum fun t _ => by rw [Nat.add_comm s]; exact w.shifted_gap p θ D s t x pos
  rw [sum_add_distrib] at gap
  refine ext.trans ?_
  unfold levelCount at small ⊢
  rw [sum_range_add,buffer]
  linarith only [small,gap,w.boundary_total p D x T,(show (s:ℝ) ≤ D from Nat.cast_le.mpr sd)]

variable (P : Measure (Samples p)) [IsProbabilityMeasure P]

def meanCount (T : ℕ) := ∫ x, w.levelCount p θ η x T ∂P

theorem count_transfer {η : ℝ} (pos : 0 < η) (law : Predict.marginals p P)
    (hs : 0 < s) (sd : s ≤ D) (T : ℕ) :
    w.meanCount p θ η P T - buffer m D - D*excess p P ≤
      (exp 1-1)*(∑ t ∈ range T, ∫ x, w.quoted p θ η D s t x ∂P) := by
  have h : w.meanCount p θ η P T ≤
      ∫ x, buffer m D + ∑ t ∈ range T, w.shifted p θ η D s t x ∂P :=
    integral_mono Integrable.of_finite Integrable.of_finite
      (fun x => w.displaced p θ D s x pos sd T)
  rw [integral_add Integrable.of_finite Integrable.of_finite,integral_const,probReal_univ,
    one_smul,integral_finset_sum _ (fun _ _ => Integrable.of_finite)] at h
  linarith only [h,w.shifted_transfer p θ η D s P law hs sd T]

end CutOverlaps.Dictionary.Frames
