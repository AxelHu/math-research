import CutOverlaps.FrameComparison

/-! The only lost levels are initial offsets or windows crossing
a start or the stopping level. No ordering of the starts is required. -/

noncomputable section
open Finset
open scoped Classical
namespace CutOverlaps.Dictionary.Frames

open MeasureTheory Real Cells
variable {E L K : Type*} [Fintype K] {m : ℕ}
    (w : Frames E L K m) (p : Fin m → Law E) (θ : K → Fin 3)
    (η : ℝ) (D s t : ℕ) (x : Samples p)

def boundary := strip D (w.stop (w.marks p x)) t +
  ∑ j, strip D (w.start (w.marks p x) j) t

theorem boundary_nn : 0 ≤ w.boundary p D t x :=
  add_nonneg (strip_nn _ _ _) (sum_nonneg fun _ _ => strip_nn _ _ _)

theorem boundary_total (T : ℕ) :
    ∑ t ∈ range T, w.boundary p D t x ≤ ((m:ℝ)+1)*D := by
  unfold boundary
  rw [sum_add_distrib,sum_comm]
  have b : ∑ j, ∑ t ∈ range T, strip D (w.start (w.marks p x) j) t ≤
      ∑ _ : Fin m, (D:ℝ) := sum_le_sum fun _ _ => strip_cost _ _ _
  exact (add_le_add (strip_cost _ _ _) b).trans_eq (by simp; ring)

theorem crossed (live : t < w.stop (w.marks p x)) (out : ¬w.interior p D t x) :
    1 ≤ w.boundary p D t x := by
  unfold boundary
  by_cases h : w.stop (w.marks p x) ≤ t+D
  · rw [strip,if_pos ⟨live,h⟩]
    exact le_add_of_nonneg_right (sum_nonneg fun _ _ => strip_nn _ _ _)
  have bad : ¬∀ j, w.start (w.marks p x) j ≤ t ∨ t+D < w.start (w.marks p x) j :=
    fun a => out ⟨lt_of_not_ge h,a⟩
  push Not at bad
  obtain ⟨j,hj⟩ := bad
  refine le_add_of_nonneg_of_le (strip_nn _ _ _) ?_
  have b := single_le_sum
    (f := fun i => strip D (w.start (w.marks p x) i) t) (fun _ _ => strip_nn _ _ _)
    (mem_univ j)
  have eq : strip D (w.start (w.marks p x) j) t = 1 := if_pos hj
  exact eq.ge.trans b

theorem late {η : ℝ} (pos : 0 < η) (done : w.stop (w.marks p x) ≤ t) :
    w.hit p θ η t x = 0 := by
  have h (j : Fin m) : ¬w.active p t j x := fun u => (not_lt.mpr done) u.2
  have eq : x ∈ w.gate p θ η t := by
    simpa only [gate,Set.mem_setOf_eq,rate,h,if_false,sum_const_zero] using pos
  exact if_neg (fun out => out eq)

theorem shifted_gap {η : ℝ} (pos : 0 < η) :
    w.hit p θ η (t+s) x ≤ w.shifted p θ η D s t x + w.boundary p D t x := by
  rw [shifted]
  split
  · exact le_add_of_nonneg_right (w.boundary_nn p D t x)
  rename_i out
  rw [zero_add]
  by_cases h : t < w.stop (w.marks p x)
  · exact (w.hit_unit p θ η (t+s) x).2.trans (w.crossed p D t x h out)
  rw [w.late p θ (t+s) x pos (by omega)]
  exact w.boundary_nn p D t x

end CutOverlaps.Dictionary.Frames
