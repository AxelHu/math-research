import MultiplicativeConvolutions.IndependentExactPrefixEntropy

/-! If an observation is an invertibly scaled fresh affine tail plus
a location determined by the shorter stopped prefix, its information
on the concatenated finite prefix decomposes into prefix information
and fresh-tail information. The affine identity may hold a.e. -/
noncomputable section
namespace MultiplicativeConvolutions.AffineExactPrefixInformation

open Set Filter MeasureTheory Topology
open scoped Classical ENNReal BigOperators
open MultiplicativeConvolutions.ExactObservationEntropy
open MultiplicativeConvolutions.ExactPrefixChainRule
open MultiplicativeConvolutions.ObservationEntropyTransport
open MultiplicativeConvolutions.ObservationEntropyAE
open MultiplicativeConvolutions.IndependentExactPrefixEntropy

variable {X Y A B I : Type*} [mx : MeasurableSpace X] [MeasurableSpace Y] [Fintype I]
  [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
  [MeasurableSpace B] [MeasurableSingletonClass B] [Fintype B]
  (Q : Measure X) [IsProbabilityMeasure Q] (P : Measure A) [IsProbabilityMeasure P]
  (R : Measure Y) [IsProbabilityMeasure R]
  (w : X→A) (hw : Measurable w) (v : X→Y) (hv : Measurable v)
  (hsplit : Q.map (fun x=>(w x,v x))=P.prod R)
  (W : Y→B) (hW : Measurable W)

include hw hv hsplit hW in
theorem independent_join_pullback (U : Y→I→ℝ) (hU : Measurable U) (K : ℕ)
    (hK : ∀ y i,-(K:ℝ)≤U y i ∧ U y i≤(K:ℝ)) :
    labelEntropy Q (MeasurableSpace.comap (fun x=>(U (v x),w x)) inferInstance) (W ∘ v)=
      labelEntropy R (MeasurableSpace.comap U inferInstance) W := by
  let f : X→A×Y := fun x=>(w x,v x)
  let g : A×Y→(I→ℝ)×A := fun q=>(U q.2,q.1)
  have h := labelEntropy_pullback Q f (hw.prodMk hv) g
    ((hU.comp measurable_snd).prodMk measurable_fst) (W ∘ Prod.snd) (hW.comp measurable_snd)
  change _=labelEntropy (Q.map f) (MeasurableSpace.comap g inferInstance) (W ∘ Prod.snd) at h
  change Q.map f=P.prod R at hsplit
  rw [hsplit] at h
  exact h.trans (independent_exact_prefix P R U hU K hK W hW)

omit mx [MeasurableSpace Y] [Fintype I] in
theorem affine_join_sigma (U : Y→I→ℝ) (c : A→I→ℝ) {r : ℝ} (hr : r≠0) :
    MeasurableSpace.comap (fun x=>(fun i=>c (w x) i+r*U (v x) i,w x)) inferInstance =
      MeasurableSpace.comap (fun x=>(U (v x),w x)) inferInstance := by
  let F : (I→ℝ)×A→(I→ℝ)×A := fun q=>(fun i=>c q.2 i+r*q.1 i,q.2)
  let G : (I→ℝ)×A→(I→ℝ)×A := fun q=>(fun i=>(q.1 i-c q.2 i)/r,q.2)
  have hc : Measurable c := measurable_of_countable _
  have hf : Measurable F := (measurable_pi_lambda _ fun i=>
    ((measurable_pi_apply i).comp (hc.comp measurable_snd)).add
      (measurable_const.mul ((measurable_pi_apply i).comp measurable_fst))).prodMk measurable_snd
  have hg : Measurable G := (measurable_pi_lambda _ fun i=>
    (((measurable_pi_apply i).comp measurable_fst).sub
      ((measurable_pi_apply i).comp (hc.comp measurable_snd))).div_const _).prodMk measurable_snd
  let L : X→(I→ℝ)×A := fun x=>(U (v x),w x)
  let M := F ∘ L
  have hGL : G ∘ M=L := by
    funext x
    change ((fun i=>(c (w x) i+r*U (v x) i-c (w x) i)/r),w x)=(U (v x),w x)
    congr 1
    funext i
    change (c (w x) i+r*U (v x) i-c (w x) i)/r=_
    rw [add_sub_cancel_left,mul_comm, mul_div_cancel_right₀ _ hr]
  change MeasurableSpace.comap M inferInstance=MeasurableSpace.comap L inferInstance
  apply le_antisymm
  · exact (hf.comp (Measurable.of_comap_le le_rfl)).comap_le
  · rw [←hGL]
    exact (hg.comp (Measurable.of_comap_le le_rfl)).comap_le

include hw hv hsplit hW in
theorem affine_exact_prefix_information
    (U : Y→I→ℝ) (hU : Measurable U) (K : ℕ)
    (hK : ∀ y i,-(K:ℝ)≤U y i ∧ U y i≤(K:ℝ))
    (F : X→I→ℝ) (hF : Measurable F) (L : ℕ)
    (hL : ∀ x i,-(L:ℝ)≤F x i ∧ F x i≤(L:ℝ))
    (c : A→I→ℝ) {r : ℝ} (hr : r≠0)
    (hAffine : ∀ᵐ x ∂Q,∀ i,F x i=c (w x) i+r*U (v x) i) :
    labelInformation Q (MeasurableSpace.comap F inferInstance) (fun x=>(w x,W (v x))) =
      labelInformation Q (MeasurableSpace.comap F inferInstance) w+
      labelInformation R (MeasurableSpace.comap U inferInstance) W := by
  let V := W ∘ v
  have hV : Measurable V := hW.comp hv
  have h₁ := exact_labelEntropy_chain Q F hF L hL w hw V hV
  have hJoin : labelEntropy Q (MeasurableSpace.comap F inferInstance ⊔
      MeasurableSpace.comap w inferInstance) V=
      labelEntropy R (MeasurableSpace.comap U inferInstance) W := by
    let F' (x : X) := fun i=>c (w x) i+r*U (v x) i
    have hc : Measurable c := measurable_of_countable _
    have hF' : Measurable F' :=
      measurable_pi_lambda _ fun i=>((measurable_pi_apply i).comp (hc.comp hw)).add
        (measurable_const.mul ((measurable_pi_apply i).comp (hU.comp hv)))
    have ha : (fun x=>(F x,w x))=ᵐ[Q](fun x=>(F' x,w x)) :=
      hAffine.mono (fun x hx=>Prod.ext (funext hx) rfl)
    have he := labelEntropy_congr_ae Q (hF.prodMk hw) (hF'.prodMk hw) hV hV ha
      (Eventually.of_forall fun _=>rfl)
    have hEq := affine_join_sigma w v U c hr
    rw [hEq] at he
    rw [←MeasurableSpace.comap_prodMk]
    exact he.trans (independent_join_pullback Q P R w hw v hv hsplit W hW U hU K hK)
  have h₀ := exact_labelEntropy_chain Q (fun _ : X=>fun _ : I=>(0:ℝ)) measurable_const 0
    (fun _ _=>by norm_num) w hw V hV
  simp only [MeasurableSpace.comap_const,bot_sup_eq] at h₀
  have hTail := independent_join_pullback Q P R w hw v hv hsplit W hW
    (fun _ : Y=>fun _ : I=>(0:ℝ)) measurable_const 0 (fun _ _=>by norm_num)
  have hj : MeasurableSpace.comap (fun x : X=>((fun _ : I=>(0:ℝ)),w x)) inferInstance =
      MeasurableSpace.comap w inferInstance := by
    have e := MeasurableSpace.comap_prodMk (mβ:=(inferInstance : MeasurableSpace (I→ℝ)))
      (mγ:=(inferInstance : MeasurableSpace A)) (fun _ : X=>fun _ : I=>(0:ℝ)) w
    simpa only [MeasurableSpace.comap_const,bot_sup_eq] using e
  change labelEntropy Q (MeasurableSpace.comap (fun x=>((fun _ : I=>(0:ℝ)),w x)) inferInstance) V = _ at hTail
  rw [hj,MeasurableSpace.comap_const] at hTail
  unfold labelInformation
  change labelEntropy Q ⊥ (fun x=>(w x,V x))-labelEntropy Q (MeasurableSpace.comap F inferInstance)
    (fun x=>(w x,V x))=_
  rw [h₀,hTail,h₁,hJoin]
  ring

end MultiplicativeConvolutions.AffineExactPrefixInformation
