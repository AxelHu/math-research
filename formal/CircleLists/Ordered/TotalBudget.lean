import CircleLists.Ordered.FieldOperator

/-! Summing the trace envelopes over a complete new scale and integrating in its radial frequency. -/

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


variable {b : I → ℝ → ℝ} {e : Finset I}

def total (e : Finset I) (b : I → ℝ → ℝ) (t : ℝ) :=
  ∑ i ∈ e, allowance (ν i) (b i) t

theorem stack_budget (t : ℝ) (hs : ∀ i ∈ e, Spectrum (ν i) (A i) (b i))
    (ha : ∀ i ∈ e, a i = 1) : Hilbert.budget (stack ν A a t) e (total ν e b t) := by
  refine ⟨fun i => allowance (ν i) (b i) t,?_,le_rfl⟩
  intro i hi
  simpa only [stack,ha i hi,one_mul] using row_hs (ν i) (A i) (a i) t (hs i hi)

variable [∀ i, SFinite (ν i)]

theorem total_integrable (h : ∀ i ∈ e, Integrable (b i) (ν i)) : Integrable (total ν e b) :=
  integrable_finset_sum _ (fun i hi => allowance_integrable (h i hi))

theorem total_int (h : ∀ i ∈ e, Integrable (b i) (ν i)) :
    (∫ t, total ν e b t) = Real.pi * ∑ i ∈ e, ∫ u, b i u ∂ν i := by
  unfold total
  rw [integral_finset_sum _ (fun i hi => allowance_integrable (h i hi)),Finset.mul_sum]
  exact sum_congr rfl (fun i hi => allowance_int (h i hi))

end Radial

end CircleLists.Ordered
