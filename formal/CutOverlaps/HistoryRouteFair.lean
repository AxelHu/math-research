import CutOverlaps.HistoryRouteRow

/-! Lift one-letter marker uniformity to a whole row, adding the
actual suffix to the conditioning data at no cost. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Route
open Cells Dictionary Line Angles
open DistinctPressure.PacketGain DistinctPressure.PacketGain.Clock

variable {K : Set unitInterval} (q : Source K) {l : ℕ} (i : Fin l)

theorem tail_pool (f : Tail q.A i → q.A → ℝ) :
    (∫ w, f (tail i w) (w i) ∂row q l) =
      ∑ t : Tail q.A i, (row q l).real {w | tail i w = t} * ∫ a, f t a ∂q.ν := by
  letI := row_prob q l
  rw [pool (row q l) (fun w => (tail i w,w i)) (fun p => f p.1 p.2),Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [integral_fintype Integrable.of_finite,Finset.mul_sum]
  simp only [current_joint,smul_eq_mul,mul_assoc]

variable {E X : Type*} {s : ℕ}

theorem tail_fair {j : q.A → Fin s} {c : q.A → E} {x : q.A → X}
    (fair : Uniform q.ν j (fun a => (c a,x a))) :
    Uniform (row q l) (fun w => j (w i)) (fun w => ((c (w i),tail i w),x (w i))) := by
  intro f
  let g (t : Tail q.A i) (p : E × X) (k : Fin s) := f ((p.1,t),p.2) k
  rw [tail_pool q i (fun t a => g t (c a,x a) (j a)),
      tail_pool q i (fun t a => ∑ k, g t (c a,x a) k),Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [mul_left_comm,fair (g t)]

end CutOverlaps.History.Route
