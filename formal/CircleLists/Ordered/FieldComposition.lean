import CircleLists.Ordered.TotalBudget

/-! Inserting a bounded input map before each Fourier fibre. -/

noncomputable section
open Finset
open scoped Classical ComplexConjugate ComplexOrder MatrixOrder

namespace CircleLists.Ordered

open MeasureTheory

namespace Radial

open scoped InnerProductSpace
variable {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable (ν : Measure ℝ) (S : ℝ → H →L[ℂ] E) (b : ℝ → ℝ)

variable {ν S b}
variable [CompleteSpace H] [CompleteSpace E]
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

theorem Field.pre (f : Field ν S b) {A : V →L[ℂ] H} {L : ℝ} (ha : ‖A‖ ≤ L) :
    Field ν (fun u => (S u).comp A) (fun u => L^2 * b u) := by
  refine ⟨f.integrable.const_mul _,fun x => f.measurable (A x),?_⟩
  filter_upwards [f.bound] with u hu
  exact hu.pre ha

theorem Field.pre_int (f : Field ν S b) {A : V →L[ℂ] H} {L : ℝ} (ha : ‖A‖ ≤ L)
    (x : V) :
    ∀ᵐ u ∂ν, (f.pre ha).op x u = S u (A x) := (f.pre ha).pack_rep x

end Radial

end CircleLists.Ordered
