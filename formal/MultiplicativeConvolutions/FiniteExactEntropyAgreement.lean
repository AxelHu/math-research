import MultiplicativeConvolutions.ExactObservationEntropy
import MultiplicativeConvolutions.StoppedPrefixGridInformation
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! The exact-observation conditional expectation definition agrees
with the original finite grid information, including null labels. -/
noncomputable section
namespace MultiplicativeConvolutions.FiniteExactEntropyAgreement

open Set Filter MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators ProbabilityTheory
open MultiplicativeConvolutions.ExactObservationEntropy
open MultiplicativeConvolutions.FiniteEntropyChain
open MultiplicativeConvolutions.FiniteEntropyConditioning
open MultiplicativeConvolutions.FiniteGridObservationEntropy
open MultiplicativeConvolutions.ActualObservationChain
open MultiplicativeConvolutions.StoppedPrefixGridInformation

variable {X A B : Type*} [MeasurableSpace X] [MeasurableSpace A] [MeasurableSpace B]
  [MeasurableSingletonClass A] [MeasurableSingletonClass B] [Fintype A] [Fintype B]
  (Q : Measure X) [IsProbabilityMeasure Q]

omit [MeasurableSpace B] [MeasurableSingletonClass B] [Fintype B] in
theorem integral_finiteLabel (W : X→A) (hW : Measurable W) (f : A→ℝ) :
    (∫ x,f (W x) ∂Q)=∑ a,obsWeight Q W a*f a := by
  letI : IsProbabilityMeasure (Q.map W) := Measure.isProbabilityMeasure_map hW.aemeasurable
  have hI : Integrable f (Q.map W) := Integrable.of_finite
  rw [←integral_map hW.aemeasurable hI.aestronglyMeasurable,integral_fintype hI]
  simp_rw [smul_eq_mul,measureReal_def,Measure.map_apply hW (measurableSet_singleton _),obsWeight]

omit [MeasurableSpace B] [MeasurableSingletonClass B] [Fintype B] in
theorem labelEntropy_bot_eq_obsEntropy (W : X→A) (hW : Measurable W) :
    labelEntropy Q ⊥ W=obsEntropy Q W := by
  unfold labelEntropy obsEntropy entropy
  apply Finset.sum_congr rfl
  intro a _
  have h : (∫ x,eventIndicator W a x ∂Q)=obsWeight Q W a := by
    unfold eventIndicator obsWeight
    rw [integral_indicator (hW (measurableSet_singleton a)),setIntegral_const,
      smul_eq_mul,mul_one,measureReal_def]
  simp only [probGiven,condExp_bot,h,integral_const,probReal_univ,one_smul]
  rfl

theorem probGiven_finiteLabel_ae (G : X→B) (hG : Measurable G) (W : X→A)
    (hW : Measurable W) (a : A) :
    probGiven Q (MeasurableSpace.comap G inferInstance) W a=ᵐ[Q]
      (fun x=>FiniteEntropyChain.cond (joint Q G W) (G x) a) := by
  haveI : Nonempty A := ⟨a⟩
  let ν := condDistrib W G Q
  have hGood (b : B) : ∀ᵐ x ∂Q,G x=b→Q (G ⁻¹' {b})≠0 := by
    by_cases hb : Q (G ⁻¹' {b})=0
    · rw [ae_iff]
      exact measure_mono_null (fun x hx=>by
        change ¬ (G x=b→Q (G ⁻¹' {b})≠0) at hx
        by_contra h
        exact hx (fun hxb=>False.elim (h hxb))) hb
    · exact Eventually.of_forall (fun _ _=>hb)
  have he : ∀ b, Q (G ⁻¹' {b})≠0→
      (ν b).real {a}=FiniteEntropyChain.cond (joint Q G W) b a := by
    intro b hb
    have h := setLIntegral_preimage_condDistrib (μ:=Q) (X:=G) (Y:=W) hG hW.aemeasurable
      (measurableSet_singleton a) (measurableSet_singleton b)
    have hEq : (∫⁻ x in G ⁻¹' {b},(ν (G x)) {a} ∂Q) =
        ∫⁻ _ in G ⁻¹' {b},(ν b) {a} ∂Q := by
      apply setLIntegral_congr_fun (hG (measurableSet_singleton _))
      intro x hx
      change (ν (G x)) {a}=(ν b) {a}
      rw [show G x=b from hx]
    change (∫⁻ x in G ⁻¹' {b},(ν (G x)) {a} ∂Q)=Q (G ⁻¹' {b}∩W ⁻¹' {a}) at h
    rw [hEq,setLIntegral_const] at h
    have h' := congrArg ENNReal.toReal h
    rw [ENNReal.toReal_mul] at h'
    have hd : (Q (G ⁻¹' {b})).toReal≠0 := (ENNReal.toReal_pos hb (measure_ne_top _ _)).ne'
    rw [FiniteEntropyChain.cond,actual_marginal_fst Q G W hG hW]
    apply (eq_div_iff hd).2
    change ((ν b) {a}).toReal*(Q (G ⁻¹' {b})).toReal=
      (Q ((fun x=>(G x,W x)) ⁻¹' {(b,a)})).toReal
    have hs : (fun x=>(G x,W x)) ⁻¹' {(b,a)}=G ⁻¹' {b}∩W ⁻¹' {a} := by
      ext x
      simp
    rw [hs]
    exact h'
  filter_upwards [(condDistrib_ae_eq_condExp (μ:=Q) hG hW (measurableSet_singleton a)).symm,
    ae_all_iff.mpr hGood] with x hx hxb
  exact hx.trans (he (G x) (hxb (G x) rfl))

theorem labelEntropy_finiteLabel_eq (G : X→B) (hG : Measurable G) (W : X→A) (hW : Measurable W) :
    labelEntropy Q (MeasurableSpace.comap G inferInstance) W=conditionalEntropy (joint Q G W) := by
  unfold labelEntropy conditionalEntropy
  calc
    _ = ∑ a,∑ b,obsWeight Q G b*Real.negMulLog (FiniteEntropyChain.cond (joint Q G W) b a) := by
      apply Finset.sum_congr rfl
      intro a _
      calc
        _ = ∫ x,Real.negMulLog (FiniteEntropyChain.cond (joint Q G W) (G x) a) ∂Q :=
          integral_congr_ae ((probGiven_finiteLabel_ae Q G hG W hW a).mono
            (fun _ hx=>congrArg Real.negMulLog hx))
        _ = _ := integral_finiteLabel Q G hG (fun b=>Real.negMulLog (FiniteEntropyChain.cond (joint Q G W) b a))
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro b _
      rw [←Finset.mul_sum,actual_marginal_fst Q G W hG hW]
      rfl

theorem labelInformation_finiteLabel_eq (G : X→B) (hG : Measurable G) (W : X→A) (hW : Measurable W) :
    labelInformation Q (MeasurableSpace.comap G inferInstance) W=finiteInformation Q W G := by
  rw [labelInformation,labelEntropy_bot_eq_obsEntropy Q W hW,labelEntropy_finiteLabel_eq Q G hG W hW]
  exact finiteInformation_symmetric Q G W hG hW

end MultiplicativeConvolutions.FiniteExactEntropyAgreement
