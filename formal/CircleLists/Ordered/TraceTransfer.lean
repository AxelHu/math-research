import CircleLists.Ordered.AdjointRate

/-! Convert Hilbert energy bounds into the physical operator estimate on a fixed spatial cell. -/

noncomputable section
open Finset
open scoped Classical ComplexConjugate ComplexOrder MatrixOrder

namespace CircleLists.Ordered

open scoped InnerProductSpace
open ContinuousLinearMap

namespace Hilbert

variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {K : I → Type*} [∀ i, NormedAddCommGroup (K i)] [∀ i, InnerProductSpace ℂ (K i)]
variable [∀ i, CompleteSpace (K i)]
variable (P : (i : I) → H →L[ℂ] K i) (s : Finset I)
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

def majorizes (T : V →L[ℂ] H) (L : ℝ) :=
  ∀ x, ‖adjoint T x‖^2 ≤ L * cost P s x

variable {P s} {T : V →L[ℂ] H} {L B : ℝ}

omit [∀ i, CompleteSpace (K i)] in
theorem trace_transfer {Y : H →L[ℂ] H} (hy : traceCost P s Y B)
    (hs : adjoint Y = Y) (ht : majorizes P s T L) (hl : 0 ≤ L) :
    HS (Y.comp T) (L*B) := by
  have ha : HS (adjoint (Y.comp T)) (L*B) := by
    rw [adjoint_comp,hs]
    intro n v hv
    apply le_trans _ (mul_le_mul_of_nonneg_left (hy n v hv) hl)
    rw [Finset.mul_sum]
    exact sum_le_sum (fun i _ => ht (Y (v i)))
  simpa only [adjoint_adjoint] using ha.star_le

theorem delta_hs {e : Finset I} [DecidableEq I] (h : Disjoint s e) (hb : budget P e B)
    (ht : majorizes P (s ∪ e) T L) (hl : 0 ≤ L) :
    HS ((delta P s e).comp T) (L*B) :=
  trace_transfer (delta_trace h hb) (delta_adjoint _ _) ht hl

variable (Q : ℝ → (i : I) → H →L[ℂ] K i) (M : (i : I) → K i →L[ℂ] K i)
variable {e : Finset I} [DecidableEq I] {C t : ℝ}

theorem derivative_hs (h : Disjoint s e) (hb : budget (Q t) e B)
    (hc : 0 ≤ C) (hm : ∀ i ∈ s ∪ e, ‖symmFactor M i‖ ≤ C)
    (hd : ∀ i ∈ s ∪ e, HasDerivAt (fun r => Q r i) ((M i).comp (Q t i)) t)
    (ht : majorizes (Q t) (s ∪ e) T L) (hl : 0 ≤ L) :
    HS ((deriv (fun r => delta (Q r) s e) t).comp T) (L*((5*C/4)^2 * B)) := by
  rw [(delta_rows Q s M hd).deriv]
  exact trace_transfer (rate_trace _ h hb hc hm) (adjoint_delta_diff Q s M hd) ht hl

end Hilbert

end CircleLists.Ordered
