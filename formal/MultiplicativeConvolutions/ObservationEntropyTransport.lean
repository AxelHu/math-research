import MultiplicativeConvolutions.ExactPrefixChainRule

/-! Exact conditional entropy is transported through measurable
pushforwards of the original law, not just through finite grids. -/
noncomputable section
namespace MultiplicativeConvolutions.ObservationEntropyTransport

open Set Filter MeasureTheory
open scoped Classical ProbabilityTheory BigOperators
open MultiplicativeConvolutions.ExactObservationEntropy

variable {X Y Z A : Type*} [mx : MeasurableSpace X] [my : MeasurableSpace Y]
  [MeasurableSpace Z] [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
  (Q : Measure X) [IsProbabilityMeasure Q]

omit [Fintype A] in
theorem probGiven_pullback (f : X→Y) (hf : Measurable f) (U : Y→Z) (hU : Measurable U)
    (W : Y→A) (hW : Measurable W) (a : A) :
    (probGiven (Q.map f) (MeasurableSpace.comap U inferInstance) W a ∘ f) =ᵐ[Q]
      probGiven Q (MeasurableSpace.comap (U ∘ f) inferInstance) (W ∘ f) a := by
  let ν := Q.map f
  letI : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map hf.aemeasurable
  let G := probGiven ν (MeasurableSpace.comap U inferInstance) W a
  let G₀ := eventIndicator W a
  let M := MeasurableSpace.comap (U ∘ f) (inferInstance : MeasurableSpace Z)
  let N := MeasurableSpace.comap U (inferInstance : MeasurableSpace Z)
  letI : MeasurableSpace X := mx
  letI : MeasurableSpace Y := my
  have hN : N ≤ my := hU.comap_le
  have hM : M ≤ mx := (hU.comp hf).comap_le
  have hC : MeasurableSpace.comap f N=M := MeasurableSpace.comap_comp
  have hFN : @Measurable X Y M N f := Measurable.of_comap_le hC.le
  have hi : Integrable G ν := integrable_condExp
  have hi₀ : Integrable G₀ ν := indicator_integrable ν W hW a
  have hfG : Integrable (G ∘ f) Q := hi.comp_aemeasurable hf.aemeasurable
  have hmG : Measurable[M] (G ∘ f) :=
    (stronglyMeasurable_condExp (μ:=ν) (m:=N) (f:=G₀)).measurable.comp hFN
  change G ∘ f =ᵐ[Q] Q[eventIndicator (W ∘ f) a|M]
  apply ae_eq_condExp_of_forall_setIntegral_eq hM
    (indicator_integrable Q (W ∘ f) (hW.comp hf) a)
    (fun _ _ _=>hfG.integrableOn) _ hmG.aestronglyMeasurable
  intro s hs _
  have hs' : MeasurableSet[MeasurableSpace.comap f N] s := by
    rwa [hC]
  obtain ⟨t,ht,rfl⟩ := hs'
  have ht' : MeasurableSet t := hN t ht
  have hMap := Measure.restrict_map (μ:=Q) hf ht'
  have hGint : (∫ x in f ⁻¹' t,G (f x) ∂Q)=(∫ y in t,G y ∂ν) := by
    rw [hMap]
    exact (integral_map hf.aemeasurable (by rw [←hMap]; exact hi.restrict.aestronglyMeasurable)).symm
  have hG₀int : (∫ x in f ⁻¹' t,G₀ (f x) ∂Q)=(∫ y in t,G₀ y ∂ν) := by
    rw [hMap]
    exact (integral_map hf.aemeasurable (by rw [←hMap]; exact hi₀.restrict.aestronglyMeasurable)).symm
  change (∫ x in f ⁻¹' t,G (f x) ∂Q)=(∫ x in f ⁻¹' t,G₀ (f x) ∂Q)
  rw [hGint,hG₀int]
  exact setIntegral_condExp hN hi₀ ht

theorem labelEntropy_pullback (f : X→Y) (hf : Measurable f) (U : Y→Z) (hU : Measurable U)
    (W : Y→A) (hW : Measurable W) :
    labelEntropy Q (MeasurableSpace.comap (U ∘ f) inferInstance) (W ∘ f)=
      labelEntropy (Q.map f) (MeasurableSpace.comap U inferInstance) W := by
  letI : IsProbabilityMeasure (Q.map f) := Measure.isProbabilityMeasure_map hf.aemeasurable
  unfold labelEntropy
  apply Finset.sum_congr rfl
  intro a _
  let G := probGiven (Q.map f) (MeasurableSpace.comap U inferInstance) W a
  have hI := negMulLog_probGiven_integrable (Q.map f) hU.comap_le W hW a
  calc
    _ = ∫ x,Real.negMulLog (G (f x)) ∂Q := integral_congr_ae
      ((probGiven_pullback Q f hf U hU W hW a).symm.mono (fun _ hx=>congrArg Real.negMulLog hx))
    _ = _ := (integral_map hf.aemeasurable hI.aestronglyMeasurable).symm

end MultiplicativeConvolutions.ObservationEntropyTransport
