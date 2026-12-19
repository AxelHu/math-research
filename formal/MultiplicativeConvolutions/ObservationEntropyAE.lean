import MultiplicativeConvolutions.ObservationEntropyTransport

/-! Changing either label or observer on a null set preserves exact
conditional entropy. This matters for the calendar-conditional affine
identity, whose conclusions hold on the supported letter fibers. -/
noncomputable section
namespace MultiplicativeConvolutions.ObservationEntropyAE

open Set Filter MeasureTheory ProbabilityTheory
open scoped Classical ProbabilityTheory BigOperators
open MultiplicativeConvolutions.ExactObservationEntropy

variable {X Z A : Type*} [MeasurableSpace X] [MeasurableSpace Z]
  [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
  (Q : Measure X) [IsProbabilityMeasure Q]

theorem labelEntropy_congr_ae {U V : X→Z} {W W' : X→A}
    (hU : Measurable U) (hV : Measurable V) (hW : Measurable W) (hW' : Measurable W')
    (hUV : U=ᵐ[Q] V) (hWW : W=ᵐ[Q] W') :
    labelEntropy Q (MeasurableSpace.comap U inferInstance) W=
      labelEntropy Q (MeasurableSpace.comap V inferInstance) W' := by
  unfold labelEntropy
  apply Finset.sum_congr rfl
  intro a _
  haveI : Nonempty A := ⟨a⟩
  have h₁ := condDistrib_ae_eq_condExp (μ:=Q) hU hW (measurableSet_singleton a)
  have h₂ := condDistrib_ae_eq_condExp (μ:=Q) hV hW' (measurableSet_singleton a)
  have hh := condDistrib_congr (mβ:=inferInstance) (μ:=Q) hWW hUV
  apply integral_congr_ae
  filter_upwards [h₁.symm,h₂.symm,hUV] with x hx hy huv
  apply congrArg Real.negMulLog
  change Q[eventIndicator W a|MeasurableSpace.comap U inferInstance] x =
    Q[eventIndicator W' a|MeasurableSpace.comap V inferInstance] x
  unfold eventIndicator
  rw [hx,hy,hh,huv]

end MultiplicativeConvolutions.ObservationEntropyAE
