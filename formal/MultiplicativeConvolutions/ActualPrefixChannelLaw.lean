import MultiplicativeConvolutions.WeightedJumpChannel
import MultiplicativeConvolutions.IndependentObservationFibers
import MultiplicativeConvolutions.StoppedPrefixGridInformation

/-! The original disintegrated prefix/tail product yields the
actual observation channel and exactly its finite mutual information. -/
noncomputable section
namespace MultiplicativeConvolutions.ActualPrefixChannelLaw
open MeasureTheory Filter Set
open MultiplicativeConvolutions.FiniteEntropyChain
open MultiplicativeConvolutions.FiniteEntropyConditioning
open MultiplicativeConvolutions.FiniteGridObservationEntropy
open MultiplicativeConvolutions.ActualObservationChain
open MultiplicativeConvolutions.IndependentObservationFibers
open MultiplicativeConvolutions.StoppedPrefixGridInformation
open MultiplicativeConvolutions.WeightedJumpChannel
open MultiplicativeConvolutions.SelectedChannelConditionalEntropy
open scoped Classical BigOperators ENNReal

variable {X Y W F : Type*}
  [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace W] [MeasurableSpace F]
  [MeasurableSingletonClass W] [MeasurableSingletonClass F] [Fintype W] [Fintype F]

omit [Fintype F] [Fintype W] in
theorem joint_prefix_tail_channel (Q : Measure X) (w : X→W) (hw : Measurable w)
    (v : X→Y) (hv : Measurable v) (P : Measure W) [IsProbabilityMeasure P]
    (R : Measure Y) [IsProbabilityMeasure R]
    (h : Q.map (fun x=>(w x,v x))=P.prod R)
    (g : X→F) (G : W→Y→F) (hG : ∀ a,Measurable (G a))
    (hEq : ∀ᵐ x ∂Q,g x=G (w x) (v x)) (a : W) (b : F) :
    joint Q w g a b=(P {a}).toReal * obsWeight R (G a) b := by
  let E : Set (W×Y) := ({a}:Set W)×ˢ(G a ⁻¹' {b})
  have hE : MeasurableSet E := (measurableSet_singleton a).prod (hG a (measurableSet_singleton b))
  have hSet : (fun x=>(w x,g x)) ⁻¹' ({(a,b)}:Set (W×F))=ᵐ[Q]
      (fun x=>(w x,v x)) ⁻¹' E := by
    filter_upwards [hEq] with x hx
    change ((w x,g x)=(a,b))=((w x=a) ∧ G a (v x)=b)
    apply propext
    constructor
    · rintro h
      obtain ⟨hW,hF⟩ := Prod.mk.inj h
      exact ⟨hW,by simpa only [hx,hW] using hF⟩
    · rintro ⟨hW,hF⟩
      exact Prod.mk.injEq _ _ _ _ |>.mpr ⟨hW,by simpa only [hx,hW] using hF⟩
  unfold joint obsWeight
  rw [measure_congr hSet,←Measure.map_apply (hw.prodMk hv) hE,h]
  unfold E
  rw [Measure.prod_prod,ENNReal.toReal_mul]

theorem prefix_information_eq_channel (Q : Measure X) [IsProbabilityMeasure Q]
    (w : X→W) (hw : Measurable w) (v : X→Y) (hv : Measurable v)
    (P : Measure W) [IsProbabilityMeasure P] (R : Measure Y) [IsProbabilityMeasure R]
    (h : Q.map (fun x=>(w x,v x))=P.prod R)
    (g : X→F) (hg : Measurable g) (G : W→Y→F) (hG : ∀ a,Measurable (G a))
    (hEq : ∀ᵐ x ∂Q,g x=G (w x) (v x)) :
    finiteInformation Q w g=channelInformation (fun a=>(P {a}).toReal) (fun a=>obsWeight R (G a)) := by
  let p (a : W) := (P {a}).toReal
  let K (a : W) := obsWeight R (G a)
  have hK (a : W) : ∑ b,K a b=1 := obsWeight_sum R (G a) (hG a)
  have he : joint Q w g=(fun a b=>p a*K a b) :=
    funext fun a=>funext fun b=>joint_prefix_tail_channel Q w hw v hv P R h g G hG hEq a b
  have hMarg : obsWeight Q g=(fun b=>∑ a,p a*K a b) := by
    funext b
    rw [←actual_marginal_snd Q w g hw hg b,he]
    rfl
  have hCond := channel_conditional_entropy p id K hK
  unfold finiteInformation channelInformation obsEntropy
  change entropy (obsWeight Q g)-conditionalEntropy (joint Q w g)=_
  rw [he,hMarg]
  exact congrArg (fun t=>entropy (fun b=>∑ a,p a*K a b)-t) hCond

end MultiplicativeConvolutions.ActualPrefixChannelLaw
