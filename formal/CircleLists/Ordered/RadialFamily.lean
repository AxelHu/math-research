import CircleLists.Ordered.WeightedNorm

/-! All rows may have different radial measures, target Hilbert spaces and signed speeds. -/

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

def stack (t : ℝ) (i : I) := row (ν i) (A i) (a i) t

def leftMap (t : ℝ) (i : I) : Lp (E i) 2 (ν i) →L[ℂ] Lp (E i) 2 (ν i) :=
  mulOp (ν i) (speed (a i) t)

theorem stack_derivative (t : ℝ) {i : I} (ha : |a i| ≤ 1) :
    Differentiates (fun r => stack ν A a r i)
      ((leftMap (E:=E) ν a t i).comp (stack ν A a t i)) t :=
  row_derivative (ν i) (A i) ha t

theorem left_bound (t : ℝ) {i : I} (ha : |a i| ≤ 1) :
    ‖leftMap (E:=E) ν a t i‖ ≤ 1/2 :=
  (mul_norm (E:=E i) (ν i) (speed (a i) t)).trans (by change |a i|/2 ≤ 1/2; linarith)

variable [CompleteSpace H] [∀ i, CompleteSpace (E i)]

theorem symmetric_bound (t : ℝ) {i : I} (ha : |a i| ≤ 1) :
    ‖Hilbert.symmFactor (leftMap (E:=E) ν a t) i‖ ≤ 1 :=
  (Hilbert.symm_bound _ (left_bound (E:=E) ν a t ha)).trans (by norm_num)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

omit [∀ i, CompleteSpace (E i)] in
theorem majorant_shift {s : Finset I} (ha : ∀ i ∈ s, |a i| ≤ 1)
    (t h : ℝ) {L : ℝ} {T : V →L[ℂ] H}
    (ht : Hilbert.majorizes (stack ν A a (t-h)) s T L) (hl : 0 ≤ L) :
    Hilbert.majorizes (stack ν A a t) s T (L*Hilbert.shiftFactor h) :=
  ht.transport hl (Hilbert.shift_one h)
    (fun i hi => row_shift (ν i) (A i) (ha i hi) t h)

end Radial

end CircleLists.Ordered
