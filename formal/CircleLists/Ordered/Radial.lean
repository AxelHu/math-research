import CircleLists.Ordered.Offset

/-! Shifted output bound for the cutoff and its first derivative at the original frequency. -/

noncomputable section
open Finset
open scoped Classical ComplexConjugate ComplexOrder MatrixOrder

namespace CircleLists.Ordered

open scoped InnerProductSpace
open ContinuousLinearMap

namespace Hilbert

open MeasureTheory

variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {K : I → Type*} [∀ i, NormedAddCommGroup (K i)] [∀ i, InnerProductSpace ℂ (K i)]
variable [∀ i, CompleteSpace (K i)]
variable (P : ℝ → (i : I) → H →L[ℂ] K i) (s : Finset I)
variable (M : (i : I) → K i →L[ℂ] K i)
variable {t : ℝ}
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

/-- The common finite measure can depend on the row and vector. Its variable is the original radial offset. -/
def OffsetRows (Q R : (i : I) → H →L[ℂ] K i) (s : Finset I) (h : ℝ) :=
  ∀ i ∈ s, ∀ x : H, ∃ (m : Measure ℝ) (a : ℝ), IsFiniteMeasure m ∧ |a| ≤ |h| ∧
    ‖Q i x‖^2 = (∫ u, lorentz u ∂m) ∧ ‖R i x‖^2 = (∫ u, lorentz (u-a) ∂m)

variable {s} {T : V →L[ℂ] H} {L B C h : ℝ}
variable {Q R : (i : I) → H →L[ℂ] K i}

omit [∀ i, CompleteSpace (K i)] in
theorem OffsetRows.transport (hr : OffsetRows Q R s h)
    (ht : majorizes R s T L) (hl : 0 ≤ L) :
    majorizes Q s T (L*shiftFactor h) := by
  apply ht.transport hl (shift_one h)
  intro i hi x
  obtain ⟨m,a,hm,ha,hq,hv⟩ := hr i hi x
  rw [hq,hv]
  exact shifted_integral m a h ha

variable {e : Finset I} [DecidableEq I]

theorem radial_hs (hs : Disjoint s e) (hb : budget (P t) e B)
    (hc : 0 ≤ C) (hm : ∀ i ∈ s ∪ e, ‖symmFactor M i‖ ≤ C)
    (hd : ∀ i ∈ s ∪ e, HasDerivAt (fun r => P r i) ((M i).comp (P t i)) t)
    (hr : OffsetRows (P t) R (s ∪ e) h)
    (ht : majorizes R (s ∪ e) T L) (hl : 0 ≤ L) :
    HS ((delta (P t) s e).comp T) (L*shiftFactor h*B) ∧
    HS ((deriv (fun r => delta (P r) s e) t).comp T)
      (L*shiftFactor h*((5*C/4)^2 * B)) := by
  have hg := hr.transport ht hl
  have hl' := mul_nonneg hl (zero_le_one.trans (shift_one h))
  exact ⟨delta_hs hs hb hg hl',derivative_hs P M hs hb hc hm hd hg hl'⟩

end Hilbert

end CircleLists.Ordered
