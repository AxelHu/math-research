import CircleLists.Ordered.RadialFamily

/-! Local shifted estimates at a fixed frequency using the actual multiplier derivatives. -/

noncomputable section
open Finset
open scoped Classical ComplexConjugate ComplexOrder MatrixOrder

namespace CircleLists.Ordered

open MeasureTheory

namespace Radial

open scoped InnerProductSpace
variable {I H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {E : I → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℂ (E i)]
variable (ν : I → Measure ℝ) (A : (i : I) → H →L[ℂ] Lp (E i) 2 (ν i)) (a : I → ℝ)

variable [CompleteSpace H] [∀ i, CompleteSpace (E i)] [DecidableEq I]
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
variable {s e : Finset I} {L B : ℝ} {T : V →L[ℂ] H}

theorem shifted_hs (t h : ℝ) (hs : Disjoint s e) (ha : ∀ i ∈ s ∪ e, |a i| ≤ 1)
    (hb : Hilbert.budget (stack ν A a t) e B)
    (ht : Hilbert.majorizes (stack ν A a (t-h)) (s ∪ e) T L) (hl : 0 ≤ L) :
    Hilbert.HS ((Hilbert.delta (stack ν A a t) s e).comp T) (L*Hilbert.shiftFactor h*B) ∧
    Hilbert.HS ((deriv (fun r => Hilbert.delta (stack ν A a r) s e) t).comp T)
      (L*Hilbert.shiftFactor h*((5/4)^2 * B)) := by
  have hg := majorant_shift ν A a ha t h ht hl
  have hl' := mul_nonneg hl (zero_le_one.trans (Hilbert.shift_one h))
  refine ⟨Hilbert.delta_hs hs hb hg hl',?_⟩
  have hm := Hilbert.derivative_hs (stack ν A a) (leftMap (E:=E) ν a t)
    hs hb (show (0 : ℝ) ≤ 1 from zero_le_one)
    (fun i hi => symmetric_bound (E:=E) ν a t (ha i hi))
    (fun i hi => stack_derivative ν A a t (ha i hi)) hg hl'
  simpa only [mul_one] using hm

end Radial

end CircleLists.Ordered
