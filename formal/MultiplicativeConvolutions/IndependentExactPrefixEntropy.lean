import MultiplicativeConvolutions.ObservationEntropyAE

/-! Conditioning on an independent finite prefix does not change the
exact entropy of a fresh finite tail label given the tail observation.
This applies to the actual independent stopped prefix/suffix law. -/
noncomputable section
namespace MultiplicativeConvolutions.IndependentExactPrefixEntropy

open Set Filter MeasureTheory Topology
open scoped Classical ENNReal BigOperators
open MultiplicativeConvolutions.ExactObservationEntropy
open MultiplicativeConvolutions.FiniteEntropyChain
open MultiplicativeConvolutions.FiniteEntropyConditioning
open MultiplicativeConvolutions.FiniteGridObservationEntropy
open MultiplicativeConvolutions.ActualObservationChain
open MultiplicativeConvolutions.FiniteExactEntropyAgreement
open MultiplicativeConvolutions.DyadicObservationFiltration
open MultiplicativeConvolutions.DyadicFiniteInformation
open MultiplicativeConvolutions.ExactPrefixChainRule

variable {A Y B Z I : Type*} [MeasurableSpace Y]
  [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
  [MeasurableSpace B] [MeasurableSingletonClass B] [Fintype B]
  [MeasurableSpace Z] [MeasurableSingletonClass Z] [Fintype Z]
  (P : Measure A) [IsProbabilityMeasure P] (R : Measure Y) [IsProbabilityMeasure R]

theorem independent_finite_prefix (U : Y→Z) (hU : Measurable U) (W : Y→B) (hW : Measurable W) :
    labelEntropy (P.prod R) (MeasurableSpace.comap (fun q : A×Y=>(U q.2,q.1)) inferInstance)
      (W ∘ Prod.snd)=labelEntropy R (MeasurableSpace.comap U inferInstance) W := by
  let F (q : A×Y) := (U q.2,q.1)
  have hF : Measurable F := (hU.comp measurable_snd).prodMk measurable_fst
  rw [labelEntropy_finiteLabel_eq (P.prod R) F hF _ (hW.comp measurable_snd),
    labelEntropy_finiteLabel_eq R U hU W hW]
  let J := joint R U W
  let J' := joint (P.prod R) F (W ∘ Prod.snd)
  have hProd (q : Z×A) (b : B) : J' q b=(P {q.2}).toReal * J q.1 b := by
    have he : (fun r : A×Y=>(F r,W r.2)) ⁻¹' {(q,b)} =
        ({q.2} : Set A)×ˢ ((fun y=>(U y,W y)) ⁻¹' {(q.1,b)}) := by
      ext r
      rcases q with ⟨c,a⟩
      simp [F]
      tauto
    unfold J' J joint obsWeight
    simp only [Function.comp_apply]
    rw [he,Measure.prod_prod,ENNReal.toReal_mul]
  have hM (q : Z×A) : marginal J' q=(P {q.2}).toReal*marginal J q.1 := by
    simp only [marginal,hProd,Finset.mul_sum]
  have hEqual (q : Z×A) : marginal J' q*entropy (FiniteEntropyChain.cond J' q)=
      (P {q.2}).toReal*(marginal J q.1*entropy (FiniteEntropyChain.cond J q.1)) := by
    rw [hM]
    by_cases hz : (P {q.2}).toReal=0
    · simp [hz]
    · have hE : FiniteEntropyChain.cond J' q=FiniteEntropyChain.cond J q.1 := by
        funext b
        unfold FiniteEntropyChain.cond
        rw [hM,hProd,mul_div_mul_left _ _ hz]
      rw [hE]
      ring
  have hMass : ∑ a,(P {a}).toReal=1 := by
    rw [←ENNReal.toReal_sum (fun a _=>measure_ne_top P {a}),sum_measure_singleton]
    simp
  unfold conditionalEntropy
  change (∑ q,marginal J' q*entropy (FiniteEntropyChain.cond J' q))=
    ∑ q,marginal J q*entropy (FiniteEntropyChain.cond J q)
  simp_rw [hEqual,Fintype.sum_prod_type,←Finset.sum_mul,hMass,one_mul]

theorem independent_exact_prefix [Fintype I] (U : Y→I→ℝ) (hU : Measurable U) (K : ℕ)
    (hK : ∀ y i,-(K:ℝ)≤U y i ∧ U y i≤(K:ℝ)) (W : Y→B) (hW : Measurable W) :
    labelEntropy (P.prod R) (MeasurableSpace.comap (fun q : A×Y=>(U q.2,q.1)) inferInstance)
      (W ∘ Prod.snd)=labelEntropy R (MeasurableSpace.comap U inferInstance) W := by
  let V : A×Y→I→ℝ := U ∘ Prod.snd
  have hV : Measurable V := hU.comp measurable_snd
  let F := joinDyadic V hV Prod.fst measurable_fst
  have hS : (⨆ n,F n)=
      MeasurableSpace.comap (fun q : A×Y=>(U q.2,q.1)) (inferInstance : MeasurableSpace ((I→ℝ)×A)) := by
    change (⨆ n,gridSigma V n⊔MeasurableSpace.comap Prod.fst inferInstance)=_
    rw [←iSup_sup,gridSigma_sup]
    exact (MeasurableSpace.comap_prodMk V Prod.fst).symm
  have h₁ := filtration_labelEntropy_tendsto (P.prod R) F (W ∘ Prod.snd) (hW.comp measurable_snd)
  have h₂ := dyadic_labelEntropy_tendsto R U hU W hW
  rw [hS] at h₁
  have he : (fun n=>labelEntropy (P.prod R) (F n) (W ∘ Prod.snd))=
      fun n=>labelEntropy R (gridSigma U n) W := by
    funext n
    change labelEntropy (P.prod R) (gridSigma V n⊔MeasurableSpace.comap Prod.fst inferInstance)
      (W ∘ Prod.snd)=_
    rw [←finiteDyadic_sigma V K n (fun x=>hK x.2),←finiteDyadic_sigma U K n hK,
      ←MeasurableSpace.comap_prodMk]
    exact independent_finite_prefix P R (finiteDyadic U K n) (measurable_finiteDyadic U hU K n) W hW
  rw [he] at h₁
  exact tendsto_nhds_unique h₁ h₂

end MultiplicativeConvolutions.IndependentExactPrefixEntropy
