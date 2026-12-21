import CutOverlaps.FrameDue

/-! Sum over the starting level and the q offsets in either order.
The conditional sums and true entropy costs are all integrated
against the actual spelling law. -/

noncomputable section
open Finset
open scoped Classical
namespace CutOverlaps.Dictionary.Frames

open MeasureTheory Real Cells Transfer
variable {E L K : Type*} [Fintype K] {m : ℕ}
    (w : Frames E L K m) (p : Fin m → Law E) (θ : K → Fin 3)
    (a : Pace (Fintype.card K)) (t : ℕ) (x : Samples p)

variable (P : Measure (Samples p)) [IsProbabilityMeasure P] (T : ℕ)

def invoice (f : ℕ → Samples p → ℝ) :=
  ∑ t ∈ range T, ∫ x, w.accrued p a t x f ∂P

def quotations := ∑ t ∈ range T, ∫ x, w.booked p θ a t x ∂P

theorem below (law : Predict.marginals p P) :
    (a.q:ℝ)*(w.meanCount p θ a.η P T - buffer m a.span - a.span*excess p P) ≤
      (exp 1-1)*w.quotations p θ a P T := by
  have h := sum_le_sum (s := range a.q) fun i hi =>
    w.count_transfer p θ a.span (a.delay i) P a.threshold law (a.delayed i)
      (a.within (mem_range.mp hi)) T
  rw [sum_const,card_range,nsmul_eq_mul,←mul_sum,sum_comm] at h
  unfold quotations booked
  simp_rw [integral_finset_sum _ (fun _ _ => Integrable.of_finite)]
  exact h

theorem above [Nonempty K] {e g : ℕ → Samples p → ℝ}
    (h : ∀ t < T, ∀ x, w.interior p a.span t x → w.due p θ a t x (e t x) (g t x)) :
    a.weight*w.quotations p θ a P T ≤
      T*a.fixed + w.invoice p a P T e + a.r*w.invoice p a P T g := by
  have each (t : ℕ) (ht : t ∈ range T) :
      a.weight*(∫ x, w.booked p θ a t x ∂P) ≤ a.fixed +
      (∫ x, w.accrued p a t x e ∂P) + a.r*(∫ x, w.accrued p a t x g ∂P) := by
    have one : (∫ x, a.weight*w.booked p θ a t x ∂P) ≤
        ∫ x, a.fixed + w.accrued p a t x e + a.r*w.accrued p a t x g ∂P :=
      integral_mono Integrable.of_finite Integrable.of_finite
        (fun x => w.due_bound p θ a t x (h t (mem_range.mp ht) x))
    rw [integral_const_mul,integral_add Integrable.of_finite Integrable.of_finite,
      integral_add Integrable.of_finite Integrable.of_finite,integral_const,
      probReal_univ,one_smul,integral_const_mul] at one
    exact one
  have u := sum_le_sum each
  rw [←mul_sum,sum_add_distrib,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,
    ←mul_sum] at u
  exact u

end CutOverlaps.Dictionary.Frames
