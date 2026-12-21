import CircleLists.Ordered.SpectralHS

/-! Uniform second-order remainder in square trace, for the actual operator derivative. -/

noncomputable section
open Finset
open scoped Classical ComplexConjugate ComplexOrder MatrixOrder

namespace CircleLists.Ordered

open MeasureTheory

namespace Radial

open scoped InnerProductSpace
variable {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable (ν : Measure ℝ) (A : H →L[ℂ] Lp E 2 ν)

variable {b : ℝ → ℝ}

theorem raw_hs (hb : Spectrum ν A b) : Hilbert.HS A (∫ u, b u ∂ν) := by
  intro n v hv
  have hu (j : Fin n) := sq_mem ν (A (v j))
  simp_rw [sq_integral]
  rw [←integral_finset_sum _ (fun j _ => hu j)]
  exact integral_mono_ae (integrable_finset_sum _ (fun j _ => hu j)) hb.1 (hb.2 n v hv)

theorem row_trace_error (hb : Spectrum ν A b) {a : ℝ} (ha : |a| ≤ 1) (t h : ℝ) :
    Hilbert.HS (row ν A a (t+h) - row ν A a t -
      (h:ℂ) • (mulOp ν (speed a t)).comp (row ν A a t)) ((h^2)^2 * ∫ u, b u ∂ν) := by
  have hk := (raw_hs ν A hb).post (operator_error (E:=E) ν ha t h)
  rw [ContinuousLinearMap.sub_comp,ContinuousLinearMap.sub_comp,ContinuousLinearMap.smul_comp,
      ContinuousLinearMap.comp_assoc] at hk
  exact hk

abbrev realRate (f : ℝ → H →L[ℂ] E) (t : ℝ) := deriv f t

theorem rate_eq {f : ℝ → H →L[ℂ] E} {g : H →L[ℂ] E} {t : ℝ}
    (h : Differentiates f g t) : realRate f t = g := h.deriv

theorem row_hs_derivative (hb : Spectrum ν A b) {a : ℝ} (ha : |a| ≤ 1) (t h : ℝ) :
    Hilbert.HS (row ν A a (t+h) - row ν A a t -
      (h:ℂ) • realRate (row ν A a) t) (h^4 * ∫ u, b u ∂ν) := by
  rw [rate_eq (row_derivative ν A ha t),show h^4 = (h^2)^2 by ring]
  exact row_trace_error ν A hb ha t h

end Radial

end CircleLists.Ordered
