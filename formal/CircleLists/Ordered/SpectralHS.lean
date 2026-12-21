import CircleLists.Ordered.FieldComposition

/-! The shifted physical error and its derivative from a measurable spectral field and its raw square trace cap. -/

noncomputable section
open Finset
open scoped Classical ComplexConjugate ComplexOrder MatrixOrder

namespace CircleLists.Ordered

open MeasureTheory

namespace Radial

open scoped InnerProductSpace
variable {I H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {E : I → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℂ (E i)]
variable (ν : I → Measure ℝ) (a : I → ℝ)

variable [CompleteSpace H] [∀ i, CompleteSpace (E i)] [DecidableEq I]
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
variable {s e : Finset I} {L : ℝ} {T : V →L[ℂ] H}

variable [∀ i, SFinite (ν i)]
variable {b : I → ℝ → ℝ} {S : (i : I) → ℝ → H →L[ℂ] E i}

def rows (f : ∀ i, Field (ν i) (S i) (b i)) := stack ν (fun i => (f i).op) a

theorem spectral_hs (f : ∀ i, Field (ν i) (S i) (b i))
    (hs : Disjoint s e) (ha : ∀ i ∈ s ∪ e, |a i| ≤ 1) (he : ∀ i ∈ e, a i = 1) :
    Integrable (total ν e b) ∧
    (∫ t, total ν e b t) = Real.pi * ∑ i ∈ e, ∫ u, b i u ∂ν i ∧
    ∀ (t h : ℝ) {T : V →L[ℂ] H} {L : ℝ}, 0 ≤ L →
      Hilbert.majorizes (rows ν a f (t-h)) (s ∪ e) T L →
      Hilbert.HS ((Hilbert.delta (rows ν a f t) s e).comp T)
        (L*Hilbert.shiftFactor h*total ν e b t) ∧
      Hilbert.HS ((deriv (fun r => Hilbert.delta (rows ν a f r) s e) t).comp T)
        (L*Hilbert.shiftFactor h*((5/4)^2 * total ν e b t)) := by
  have hi : ∀ i ∈ e, Integrable (b i) (ν i) := fun i _ => (f i).integrable
  refine ⟨total_integrable ν hi,total_int ν hi,?_⟩
  intro t h T L hl ht
  have hb := stack_budget ν (fun i => (f i).op) a t (fun i _ => (f i).spectrum) he
  exact shifted_hs ν (fun i => (f i).op) a t h hs ha hb ht hl

end Radial

end CircleLists.Ordered
