import CircleLists.Ordered.CellSum

/-! From actual measurable supports and local input bounds to the compressed integral operator. -/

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
variable {I J : Type*} [DecidableEq J] {K : I → Type*}
variable [∀ i, NormedAddCommGroup (K i)] [∀ i, InnerProductSpace ℂ (K i)]
variable [∀ i, CompleteSpace (K i)]
variable {P : (i : I) → Lp ℂ 2 ρ →L[ℂ] K i} {s : Finset I} {t : Finset J} {a : I → J}
variable {G : J → Lp ℂ 2 ρ →L[ℂ] Lp ℂ 2 ρ} {R U C' r B : ℝ}


theorem spatial_small
    (A B' : J → Set Z) (hA : ∀ j, MeasurableSet (A j)) (hB : ∀ j, MeasurableSet (B' j))
    (ha : ∀ i ∈ s, a i ∈ t)
    (hout : ∀ᵐ z ∂ρ, load t A z ≤ R^2) (hin : ∀ᵐ z ∂ρ, load t B' z ≤ U^2)
    (hG : ∀ j ∈ t, ∀ x : Lp ℂ 2 ρ, ∀ᵐ z ∂ρ, z ∉ A j → (G j x) z = 0)
    (hp : ∀ j ∈ t, ∀ x, ‖G j x‖ ≤ C' * (Hilbert.grouped P s a x j + ‖cut ρ (hB j) x‖))
    (hR : 0 ≤ R) (hU' : 0 ≤ U) (hC : 0 ≤ C') (hb : 0 ≤ B) (hr : 0 ≤ r)
    (hU : ∀ x : Lp ℂ 2 ρ, energy ρ (upper μ ν f D) x ≤
      B*‖x‖^2 + r * ∑ j ∈ t, (⟪G j x,x⟫_ℂ).re) :
    ‖(Hilbert.solve P s).comp (maskedOperator μ h hf ρ)‖^2 ≤ B+r*(C'*(R/2+U*R)) := by
  let data : Hilbert.Actions P s a t G R U C' :=
    { output := fun j => cut ρ (hA j)
      input := fun j => cut ρ (hB j)
      assigned := ha
      outer := load_le ρ t A hA hout
      inner := load_le ρ t B' hB hin
      supported := fun j hj x => supported_form ρ (hA j) x _ (hG j hj x)
      domination := hp
      r_nn := hR
      u_nn := hU'
      c_nn := hC }
  exact small_masked μ h hf data hb hr hU

end Average

end CircleLists.Ordered
