import CutOverlaps.FrameForecast

/-! Prediction errors for one offset use at most D times the
joint excess. Also count the starts crossing one fixed boundary. -/

noncomputable section
open Finset
open scoped Classical
namespace CutOverlaps.Dictionary.Frames

open MeasureTheory Real Cells
variable {E L K : Type*} [Fintype K] {m : ℕ}
    (w : Frames E L K m) (p : Fin m → Law E) (θ : K → Fin 3)
    (η : ℝ) (D s t : ℕ) (x : Samples p)

variable (P : Measure (Samples p)) [IsProbabilityMeasure P]

theorem excess_nn (law : Predict.marginals p P) : 0 ≤ excess p P := by
  have h := Predict.nonnegative (Predict.support p P)
  rw [Predict.excess p P law] at h
  exact h

theorem shifted_transfer (law : Predict.marginals p P) (hs : 0 < s) (sd : s ≤ D) (T : ℕ) :
    ∑ t ∈ range T, (∫ x, w.shifted p θ η D s t x ∂P) ≤
      (exp 1-1)*(∑ t ∈ range T, ∫ x, w.quoted p θ η D s t x ∂P) +
        (D:ℝ)*excess p P := by
  have h := History.exchange hs (Predict.support p P)
    (fun _ _ h => w.earlier p θ h) (w.history_live p θ)
    (w.shifted_unit p θ η D s) (w.shifted_visible p θ η D s) 1 T
  simp only [one_mul,w.quoted_eq,Predict.excess p P law] at h
  exact h.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr sd) (excess_nn p P law)))

def strip (D u t : ℕ) : ℝ := if t < u ∧ u ≤ t+D then 1 else 0

theorem strip_nn (D u t : ℕ) : 0 ≤ strip D u t := by
  unfold strip
  split <;> simp

theorem strip_cost (D u T : ℕ) : ∑ t ∈ range T, strip D u t ≤ D := by
  let S := (range T).filter fun t => t < u ∧ u ≤ t+D
  have h : S ⊆ Ico (u-D) u := by
    intro t ht
    obtain ⟨_,h1,h2⟩ := mem_filter.mp ht
    rw [mem_Ico]
    omega
  have a := card_le_card h
  rw [Nat.card_Ico] at a
  have b : S.card ≤ D := by omega
  unfold strip
  rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact Nat.cast_le.mpr b

end CutOverlaps.Dictionary.Frames
