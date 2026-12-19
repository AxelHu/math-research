import MultiplicativeConvolutions.OriginalClockObservableMeans
import MultiplicativeConvolutions.JointCalendarRunMeasurable

/-! The physical tail state and remaining calendar have the original
joint Haar/prior law as a measurable pair of random variables. -/
noncomputable section
namespace MultiplicativeConvolutions.HaarCalendarTailEvent

open Filter MeasureTheory Set ProbabilityTheory
open MultiplicativeConvolutions.ActualRenewalState
open MultiplicativeConvolutions.ActualClockRescaling
open MultiplicativeConvolutions.ActualAffineCalendarCoding
open MultiplicativeConvolutions.ActualFreshCalendarAverage
open MultiplicativeConvolutions.DependentStoppedCalendarLaw
open MultiplicativeConvolutions.DependentCalendarActualCut
open MultiplicativeConvolutions.BernoulliPrefixLaw
open MultiplicativeConvolutions.SignedClockGroup
open MultiplicativeConvolutions.ClockHaarDensity
open MultiplicativeConvolutions.OriginalClockObservableMeans
open MultiplicativeConvolutions.AveragedOriginalClockEntropy
open MultiplicativeConvolutions.HaarStationaryEntropyRate
open MultiplicativeConvolutions.CalendarBlockEntropySum
open MultiplicativeConvolutions.JointCalendarRunMeasurable
open scoped Classical ENNReal

variable {I : Type*} [Fintype I] {m : I→ℕ} {V : I→Type*}
    [∀ i,MeasurableSpace (V i)] [∀ i,MeasurableSingletonClass (V i)] [∀ i,Fintype (V i)]
    [∀ i,NeZero (m i)]
    (μ : ∀ i,Measure (Fin (m i))) [∀ i,IsProbabilityMeasure (μ i)] (g : ∀ i,Fin (m i)→V i)
    (s : ∀ i,Fin (m i)→ℝ) (e σ : ∀ i,V i→ℝ) {δ : ℝ} (hδ : 0<δ)
    (hD : ∀ i j,δ≤clockDuration (s i) j) (hE : ∀ i l,δ≤e i l)
    (hde : ∀ i j,clockDuration (s i) j=e i (g i j)) (hs : ∀ i j,s i j=σ i (g i j))
    (hs₀ : ∀ i j,0 < |s i j|)
    (p : ∀ i,Fin (m i)→ℝ) (hp : ∀ i j,0<p i j) (hp1 : ∀ i,∑ j,p i j=1)
    (hμ : ∀ i j,μ i {j}=ENNReal.ofReal (p i j))
    (H : Measure (clockGroup s)) [H.IsAddHaarMeasure]
    {L : ℝ} (hL : ∀ i j,clockDuration (s i) j≤L)

def physicalCalendarPair (z : clockGroup s×Flat V) : State I×Flat V :=
  (embedState z.1.val,z.2)

omit [Fintype I] [∀ (i : I), MeasurableSingletonClass (V i)] [(i : I) → Fintype (V i)] [∀ (i : I), NeZero (m i)] in
theorem measurable_physicalCalendarPair : Measurable (physicalCalendarPair (V:=V) s) :=
  ((measurable_physical_embed.comp measurable_subtype_coe).comp measurable_fst).prodMk measurable_snd

set_option maxHeartbeats 1500000 in
include hde hs hs₀ hp hp1 hμ hD hL in
theorem haar_calendarStep_preserves_joint_law (t : ℝ) (ht : 0≤t) :
    let Q := (normalized s p H).prod (calLaw μ g)
    Q.map (calendarStep e σ hδ hE t ∘ physicalCalendarPair s)=Q.map (physicalCalendarPair s) := by
  intro Q
  haveI : IsProbabilityMeasure (normalized s p H) :=
    normalized_probability s p (fun i j=>(hp i j).le) hp1 hδ hD hL H
  haveI : IsProbabilityMeasure Q := by unfold Q; infer_instance
  let F := physicalCalendarPair (V:=V) s
  let G := calendarStep e σ hδ hE t ∘ F
  have hF : Measurable F := measurable_physicalCalendarPair s
  have hG : Measurable G := (joint_calendarStep_measurable e σ hδ hE
    (fun _=>measurable_of_countable _) (fun _=>measurable_of_countable _) t).comp hF
  apply Measure.ext
  intro U hU
  rw [Measure.map_apply hG hU,Measure.map_apply hF hU]
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top Q _) (measure_ne_top Q _)).mp
  let f := U.indicator (fun _=>(1:ℝ))
  have hf : Measurable f := measurable_const.indicator hU
  have hf₀ (z : State I×Flat V) : 0≤f z := indicator_nonneg (fun _ _=>zero_le_one) _
  have hf₁ (z : State I×Flat V) : f z≤1 := indicator_le_self' (fun _ _=>zero_le_one) _
  have HF : (fun x=>f (F x))=(F ⁻¹' U).indicator (fun _=>(1:ℝ)) := by
    ext x
    simp [f,indicator_apply]
  have HG : (fun x=>f (G x))=(G ⁻¹' U).indicator (fun _=>(1:ℝ)) := by
    ext x
    simp [f,indicator_apply]
  have hIF : Integrable (fun x=>f (F x)) Q := Integrable.of_bound (hf.comp hF).aestronglyMeasurable 1
    (Eventually.of_forall fun x=>by rw [Real.norm_of_nonneg (hf₀ _)]; exact hf₁ _)
  have hIG : Integrable (fun x=>f (G x)) Q := Integrable.of_bound (hf.comp hG).aestronglyMeasurable 1
    (Eventually.of_forall fun x=>by rw [Real.norm_of_nonneg (hf₀ _)]; exact hf₁ _)
  have h := haar_fresh_observable_mean μ g s e σ hde hs hδ hD hE hs₀ p hp hp1 hμ H t ht
    f hf 1 hf₀ hf₁
  change (∫ v,∫ cal,f (G (v,cal)) ∂calLaw μ g ∂normalized s p H)=
    (∫ v,∫ cal,f (F (v,cal)) ∂calLaw μ g ∂normalized s p H) at h
  rw [←integral_prod _ hIG,←integral_prod _ hIF,HG,HF,
    integral_indicator_const _ (hG hU),integral_indicator_const _ (hF hU)] at h
  simpa only [smul_eq_mul,mul_one,Measure.real] using h

end MultiplicativeConvolutions.HaarCalendarTailEvent
