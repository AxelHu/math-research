import MultiplicativeConvolutions.DyadicFiniteInformation

/-! Conditional entropy chain rule when the exact observation is a
bounded real vector and both stopped labels are finite. Proved first
on the original finite probability weights, then passed to the exact
conditioning sigma-algebra (also after adjoining the shorter prefix). -/
noncomputable section
namespace MultiplicativeConvolutions.ExactPrefixChainRule

open Set Filter MeasureTheory Topology
open scoped Classical ProbabilityTheory BigOperators
open MultiplicativeConvolutions.DyadicObservationFiltration
open MultiplicativeConvolutions.ExactObservationEntropy
open MultiplicativeConvolutions.FiniteEntropyChain
open MultiplicativeConvolutions.FiniteEntropyConditioning
open MultiplicativeConvolutions.FiniteGridObservationEntropy
open MultiplicativeConvolutions.ActualObservationChain
open MultiplicativeConvolutions.FiniteExactEntropyAgreement
open MultiplicativeConvolutions.DyadicFiniteInformation

variable {X A B Z I : Type*} [mx : MeasurableSpace X]
  [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
  [MeasurableSpace B] [MeasurableSingletonClass B] [Fintype B]
  [MeasurableSpace Z] [MeasurableSingletonClass Z] [Fintype Z]
  (Q : Measure X) [IsProbabilityMeasure Q]

omit [IsProbabilityMeasure Q] [MeasurableSpace A] [MeasurableSpace B] [MeasurableSingletonClass A] [MeasurableSingletonClass B] in
theorem obsEntropy_equiv (W : X→A) (e : A≃B) :
    obsEntropy Q (e ∘ W)=obsEntropy Q W := by
  unfold obsEntropy entropy
  rw [←e.sum_comp]
  apply Finset.sum_congr rfl
  intro a _
  congr 2
  unfold obsWeight
  congr 2
  ext x
  simp only [mem_preimage,Function.comp_apply,mem_singleton_iff,e.apply_eq_iff_eq]

theorem finite_condEntropy_eq_joint_sub (G : X→Z) (hG : Measurable G) (W : X→A) (hW : Measurable W) :
    labelEntropy Q (MeasurableSpace.comap G inferInstance) W =
      obsEntropy Q (fun x=>(G x,W x))-obsEntropy Q G := by
  rw [labelEntropy_finiteLabel_eq Q G hG W hW]
  have h := entropy_joint_chain (joint Q G W) (fun _ _=>ENNReal.toReal_nonneg)
  have he : marginal (joint Q G W)=obsWeight Q G := funext (actual_marginal_fst Q G W hG hW)
  rw [he] at h
  unfold conditionalEntropy
  change obsEntropy Q (fun x=>(G x,W x))=obsEntropy Q G+
    ∑ a,obsWeight Q G a*entropy (FiniteEntropyChain.cond (joint Q G W) a) at h
  rw [he]
  linarith only [h]

theorem finite_labelEntropy_chain (G : X→Z) (hG : Measurable G) (W : X→A) (hW : Measurable W)
    (V : X→B) (hV : Measurable V) :
    labelEntropy Q (MeasurableSpace.comap G inferInstance) (fun x=>(W x,V x)) =
      labelEntropy Q (MeasurableSpace.comap G inferInstance) W+
        labelEntropy Q ((MeasurableSpace.comap G inferInstance)⊔(MeasurableSpace.comap W inferInstance)) V := by
  rw [←MeasurableSpace.comap_prodMk G W]
  rw [finite_condEntropy_eq_joint_sub Q G hG _ (hW.prodMk hV),
    finite_condEntropy_eq_joint_sub Q G hG W hW]
  have h := finite_condEntropy_eq_joint_sub Q (fun x=>(G x,W x)) (hG.prodMk hW) V hV
  change labelEntropy Q (MeasurableSpace.comap (fun x=>(G x,W x)) (MeasurableSpace.prod (inferInstance : MeasurableSpace Z) (inferInstance : MeasurableSpace A))) V = _ at h
  rw [h]
  have hEq := obsEntropy_equiv Q (fun x=>((G x,W x),V x)) (Equiv.prodAssoc Z A B)
  change obsEntropy Q (fun x=>(G x,(W x,V x)))=obsEntropy Q (fun x=>((G x,W x),V x)) at hEq
  rw [hEq]
  ring

omit [IsProbabilityMeasure Q] [MeasurableSingletonClass A] [Fintype A] in
def joinDyadic (U : X→I→ℝ) (hU : Measurable U) (W : X→A) (hW : Measurable W) : Filtration ℕ mx where
  seq := fun n=>gridSigma U n⊔MeasurableSpace.comap W inferInstance
  mono' := fun _ _ h=>sup_le_sup_right (gridSigma_mono U h) _
  le' := fun n=>sup_le ((measurable_grid U hU n).comap_le) hW.comap_le

theorem exact_labelEntropy_chain [Fintype I] (U : X→I→ℝ) (hU : Measurable U) (K : ℕ)
    (hK : ∀ x i,-(K:ℝ)≤U x i ∧ U x i≤(K:ℝ))
    (W : X→A) (hW : Measurable W) (V : X→B) (hV : Measurable V) :
    labelEntropy Q (MeasurableSpace.comap U inferInstance) (fun x=>(W x,V x)) =
      labelEntropy Q (MeasurableSpace.comap U inferInstance) W+
        labelEntropy Q ((MeasurableSpace.comap U inferInstance)⊔(MeasurableSpace.comap W inferInstance)) V := by
  have h₁ := dyadic_labelEntropy_tendsto Q U hU (fun x=>(W x,V x)) (hW.prodMk hV)
  have h₂ := dyadic_labelEntropy_tendsto Q U hU W hW
  have hF : (⨆ n,joinDyadic U hU W hW n)=
      (MeasurableSpace.comap U inferInstance)⊔(MeasurableSpace.comap W inferInstance) := by
    change (⨆ n,gridSigma U n⊔MeasurableSpace.comap W inferInstance)=_
    rw [←iSup_sup,gridSigma_sup]
  have h₃ := filtration_labelEntropy_tendsto Q (joinDyadic U hU W hW) V hV
  rw [hF] at h₃
  have h := h₂.add h₃
  have hEq : (fun n=>labelEntropy Q (gridSigma U n) (fun x=>(W x,V x))) =
      (fun n=>labelEntropy Q (gridSigma U n) W+labelEntropy Q (joinDyadic U hU W hW n) V) := by
    funext n
    change labelEntropy Q (gridSigma U n) (fun x=>(W x,V x)) =
      labelEntropy Q (gridSigma U n) W+
        labelEntropy Q (gridSigma U n⊔MeasurableSpace.comap W inferInstance) V
    rw [←finiteDyadic_sigma U K n hK]
    exact finite_labelEntropy_chain Q _ (measurable_finiteDyadic U hU K n) W hW V hV
  rw [hEq] at h₁
  exact tendsto_nhds_unique h₁ h

end MultiplicativeConvolutions.ExactPrefixChainRule
