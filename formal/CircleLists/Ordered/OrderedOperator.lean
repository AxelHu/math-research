import CircleLists.Ordered.L2Pair

/-! From arbitrary nested masks to a genuine operator and its Hilbert-space comparison. -/

noncomputable section
open Finset
open scoped Classical ComplexConjugate ComplexOrder MatrixOrder

namespace CircleLists.Ordered

open MeasureTheory

namespace Average

open scoped InnerProductSpace

variable {Z W C Ω : Type*}
variable [MeasurableSpace Z] [MeasurableSpace W] [MeasurableSpace Ω]
variable {ν : Measure W} {f : Z → W → ℂ} {D : Ω → List (Mask Z W C)} {g : W → ℝ}
variable [SFinite ν] (μ : Measure Ω) [IsProbabilityMeasure μ]
variable {ρ : Measure Z} [IsProbabilityMeasure ρ] {x : Z → ℂ}
variable (h : Joint D) (hf : Majorized ν f g)

def maskedOperator (ρ : Measure Z) [IsProbabilityMeasure ρ] : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ρ :=
  operator (masked_rows μ h hf) ρ

theorem operator_formula (ρ : Measure Z) [IsProbabilityMeasure ρ] (b : Lp ℂ 2 ν) :
    ∀ᵐ z ∂ρ, maskedOperator μ h hf ρ b z = ∫ w, f z w * symbol μ D z w * b w ∂ν :=
  operator_rep (masked_rows μ h hf) ρ b

theorem hilbert_order (a : Lp ℂ 2 ρ) :
    ‖ContinuousLinearMap.adjoint (maskedOperator μ h hf ρ) a‖^2 ≤
      energy ρ (upper μ ν f D) a := by
  rw [maskedOperator,adjoint_norm]
  exact (ordered_adjoint μ h hf (Lp.memLp a)).2

variable {I J : Type*} [DecidableEq J] {K : I → Type*}
variable [∀ i, NormedAddCommGroup (K i)] [∀ i, InnerProductSpace ℂ (K i)]
variable [∀ i, CompleteSpace (K i)]
variable {P : (i : I) → Lp ℂ 2 ρ →L[ℂ] K i} {s : Finset I} {t : Finset J} {a : I → J}
variable {G : J → Lp ℂ 2 ρ →L[ℂ] Lp ℂ 2 ρ} {R U C' r B : ℝ}

theorem small_masked (hG : Hilbert.Actions P s a t G R U C')
    (hb : 0 ≤ B) (hr : 0 ≤ r)
    (hU : ∀ x : Lp ℂ 2 ρ, energy ρ (upper μ ν f D) x ≤
      B*‖x‖^2 + r * ∑ j ∈ t, (⟪G j x,x⟫_ℂ).re) :
    ‖(Hilbert.solve P s).comp (maskedOperator μ h hf ρ)‖^2 ≤ B+r*(C'*(R/2+U*R)) :=
  hG.small (fun x => (hilbert_order μ h hf x).trans (hU x)) hb hr

end Average

end CircleLists.Ordered
