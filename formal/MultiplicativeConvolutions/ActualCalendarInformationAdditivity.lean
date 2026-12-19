import MultiplicativeConvolutions.OriginalClockBlockEntropy
import MultiplicativeConvolutions.AffineExactPrefixInformation
import MultiplicativeConvolutions.ExactInformationLabelEncoding
import MultiplicativeConvolutions.FirstCutComposition
import MultiplicativeConvolutions.ConcatenatedStoppedLabels

/-! Exact stopped-label information is additive across a split of the
original elapsed time, before averaging over calendars or states. -/
noncomputable section
namespace MultiplicativeConvolutions.ActualCalendarInformationAdditivity

open Filter MeasureTheory Set ProbabilityTheory
open MultiplicativeConvolutions.IndependentCalendarPosterior
open MultiplicativeConvolutions.FiniteCalendarFiberKernel
open MultiplicativeConvolutions.DependentStoppedCalendarLaw
open MultiplicativeConvolutions.DependentCalendarActualCut
open MultiplicativeConvolutions.ActualAffineCalendarCoding
open MultiplicativeConvolutions.CompactSubsystemCoding
open MultiplicativeConvolutions.ClockMatrixObservations
open MultiplicativeConvolutions.ActualClockRescaling
open MultiplicativeConvolutions.ActualRenewalState
open MultiplicativeConvolutions.FiniteGridObservationEntropy
open MultiplicativeConvolutions.ConditionalGridEntropy
open MultiplicativeConvolutions.StoppedAffineGridEntropy
open MultiplicativeConvolutions.ExactObservationEntropy
open MultiplicativeConvolutions.AffineExactPrefixInformation
open MultiplicativeConvolutions.ExactInformationLabelEncoding
open MultiplicativeConvolutions.FirstCutComposition
open MultiplicativeConvolutions.ConcatenatedStoppedLabels
open scoped Classical BigOperators

variable {I J : Type*} [Fintype I] [Fintype J] {m : I→ℕ} {E : I→Set ℝ}
  {V : I→Type*} [∀ i,MeasurableSpace (V i)] [∀ i,MeasurableSingletonClass (V i)] [∀ i,Fintype (V i)]

def calExactInfo (P : J→I→ℝ) (C : ∀ i,CodingData (E i) (m i))
    (μ : ∀ i,Measure (Fin (m i))) [∀ i,IsProbabilityMeasure (μ i)]
    (g : ∀ i,Fin (m i)→V i) (e : ∀ i,V i→ℝ)
    {δ : ℝ} (hδ : 0<δ) (hE : ∀ i l,δ≤e i l)
    (t : ℝ) (c₀ : State I) (c : Flat V) : ℝ :=
  labelInformation (productPosterior (fun p : I×ℕ=>μ p.1) (fun p=>g p.1) c)
    (MeasurableSpace.comap (obs P C c₀) inferInstance)
    (pre (X:=fun i=>Fin (m i)) (calCut e hδ hE t (fun i=>(c₀ i).1) c))

variable [∀ i,NeZero (m i)]

set_option maxHeartbeats 1600000 in
theorem actual_calendar_information_add
    (P : J→I→ℝ) (C : ∀ i,CodingData (E i) (m i)) (B : ℕ)
    (hB : ∀ j,diameterBudget P C j≤B)
    (μ : ∀ i,Measure (Fin (m i))) [∀ i,IsProbabilityMeasure (μ i)]
    (g : ∀ i,Fin (m i)→V i) (b s : ∀ i,Fin (m i)→ℝ)
    (hMaps : ∀ i j z,((C i).S j).map z=b i j+s i j*z)
    (e σ : ∀ i,V i→ℝ) (hde : ∀ i j,clockDuration (s i) j=e i (g i j))
    (hs : ∀ i j,s i j=σ i (g i j)) (hs₀ : ∀ i j,0 < |s i j|)
    {δ : ℝ} (hδ : 0<δ) (hD : ∀ i j,δ≤clockDuration (s i) j) (hE : ∀ i l,δ≤e i l)
    (t u : ℝ) (hu : 0≤u) (c₀ : State I)
    (hc : validSlope c₀) (hc₀ : ∀ i,0≤(c₀ i).1) :
    ∀ᵐ c ∂priorLabels (fun p : I×ℕ=>μ p.1) (fun p=>g p.1),
      let k := calCut e hδ hE t (fun i=>(c₀ i).1) c
      calExactInfo P C μ g e hδ hE (t+u) c₀ c=
        calExactInfo P C μ g e hδ hE t c₀ c+
        calExactInfo P C μ g e hδ hE u (nextCalState e σ hδ hE t c₀ c) (rest k c) := by
  let κ : Kernel (Flat V) (Letters m) := productPosterior (fun p : I×ℕ=>μ p.1) (fun p=>g p.1)
  have haff := posterior_actual_affine_split μ C b s hMaps g e σ hde hs hδ hD hE t c₀
  have hcal := posterior_ae_same_calendar (fun p : I×ℕ=>μ p.1) (fun p=>g p.1)
  filter_upwards [haff,hcal] with c hF' hC'
  let k := calCut e hδ hE t (fun i=>(c₀ i).1) c
  let c₁ := nextCalState e σ hδ hE t c₀ c
  let W : Measure (Prefix k (fun i=>Fin (m i))) := Measure.infinitePi (fun p : Σ i,Fin (k i)=>atomKernel (μ p.1) (g p.1) (c (p.1,p.2.val)))
  have hsplit := dependent_stopped_posterior_split μ g (calCut e hδ hE t (fun i=>(c₀ i).1)) c
  change (κ c).map (fun x : Letters m=>(pre k x,rest k x))=W.prod (κ (rest k c)) at hsplit
  haveI : IsProbabilityMeasure W := inferInstanceAs <| IsProbabilityMeasure (Measure.infinitePi _)
  have hcValid : ∀ i,|(c₀ i).2|≤1 := by
    intro i
    rw [hc i,←Real.exp_zero,Real.exp_le_exp]
    exact neg_nonpos.mpr (hc₀ i)
  obtain ⟨x,hx⟩ := hC'.exists
  have hc₁ : ∀ i,|(c₁ i).2|≤1 := by
    change ∀ i,|(nextCalState e σ hδ hE t c₀ c i).2|≤1
    rw [←nextCalState_exact g s e σ hde hs hδ hD hE t c₀ c x hx]
    exact actual_advance_slope_le_one s hs₀ hδ hD t c₀ hc _
  let F := obs P C c₀
  let G := obs P C c₁
  let Z := fun w=>matrixRead P (centerFromWord C c₀ (n:=k) w)
  have hF : Measurable F := (measurable_obs P C).comp (measurable_const.prodMk measurable_id)
  have hG : Measurable G := (measurable_obs P C).comp (measurable_const.prodMk measurable_id)
  have hD₁ y j : |G y j|≤(B:ℝ) := (readout_bound P C c₁ hc₁ y j).trans (hB j)
  have hD₀ y j : |F y j|≤(B:ℝ) := (readout_bound P C c₀ hcValid y j).trans (hB j)
  have hA : ∀ᵐ x ∂κ c,∀ j,F x j=Z (pre k x) j+(Real.exp t)⁻¹*G (rest k x) j := by
    filter_upwards [hF'] with x hx j
    unfold F G Z obs
    rw [←Real.exp_neg,←matrixRead_add_scaled]
    congr 1
    funext i
    exact hx i
  let l := calCut e hδ hE u (fun i=>(c₁ i).1) (rest k c)
  have h := affine_exact_prefix_information (κ c) W (κ (rest k c))
    (pre k) (measurable_pre k) (rest k) (measurable_rest k) hsplit (pre l) (measurable_pre l)
    G hG B (fun y j=>abs_le.mp (hD₁ y j)) F hF B (fun x j=>abs_le.mp (hD₀ x j))
    Z (inv_ne_zero (Real.exp_pos t).ne') hA
  have hK : calCut e hδ hE (t+u) (fun i=>(c₀ i).1) c=fun i=>k i+l i :=
    funext (calCut_add e σ hδ hE t u hu c₀ c)
  have hInfo : calExactInfo P C μ g e hδ hE (t+u) c₀ c =
      labelInformation (κ c) (MeasurableSpace.comap F inferInstance) (pre (fun i=>k i+l i)) := by
    unfold calExactInfo
    rw [hK]
  have hComp := labelInformation_comp_injective (κ c) (MeasurableSpace.comap F inferInstance)
    (pre (fun i=>k i+l i)) (splitWord k l) (splitWord_injective k l)
  change labelInformation (κ c) (MeasurableSpace.comap F inferInstance)
    (fun x=>(pre k x,pre l (rest k x)))=_ at hComp
  rw [hInfo,←hComp,h]
  rfl

end MultiplicativeConvolutions.ActualCalendarInformationAdditivity
