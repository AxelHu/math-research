import MultiplicativeConvolutions.HaarCalendarTailEvent
import MultiplicativeConvolutions.CompactClockStateSpace
import MultiplicativeConvolutions.OriginalEntropyUniformLower

/-! The physical tail state and remaining calendar have the original
joint Haar/prior law as a measurable pair of random variables. -/
noncomputable section
namespace MultiplicativeConvolutions.HaarTransportJointException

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

open MultiplicativeConvolutions.HaarCalendarTailEvent
open MultiplicativeConvolutions.CompactClockStateSpace
open MultiplicativeConvolutions.OriginalEntropyUniformLower

set_option maxHeartbeats 1400000 in
include hde hs hs₀ hp hp1 hμ hD hL in
theorem haar_transport_joint_exception
    (maxLetter : ∀ i,Fin (m i))
    (hMax : ∀ i j,clockDuration (s i) j≤clockDuration (s i) (maxLetter i))
    (t : ℝ) (ht : 0≤t) (U : Set (State I×Flat V)) (hU : MeasurableSet U) (ε : ℝ) (hε : 0≤ε)
    (hSec : ∀ v : admissible s maxLetter,
      (calLaw μ g).real (Prod.mk (embedState v.val.val) ⁻¹' U)≤ε) :
    let Q := (normalized s p H).prod (calLaw μ g)
    Q.real ((calendarStep e σ hδ hE t ∘ physicalCalendarPair s) ⁻¹' U)≤ε := by
  intro Q
  haveI : IsProbabilityMeasure (normalized s p H) :=
    normalized_probability s p (fun i j=>(hp i j).le) hp1 hδ hD hL H
  haveI : IsProbabilityMeasure Q := by unfold Q; infer_instance
  let F := physicalCalendarPair (V:=V) s
  let G := calendarStep e σ hδ hE t ∘ F
  have hF : Measurable F := measurable_physicalCalendarPair s
  have hG : Measurable G := (joint_calendarStep_measurable e σ hδ hE
    (fun _=>measurable_of_countable _) (fun _=>measurable_of_countable _) t).comp hF
  have hLaw : Q.map G=Q.map F := haar_calendarStep_preserves_joint_law μ g s e σ hδ hD hE hde hs hs₀
    p hp hp1 hμ H hL t ht
  have hM : Q (G ⁻¹' U)=Q (F ⁻¹' U) := by
    rw [←Measure.map_apply hG hU, hLaw, Measure.map_apply hF hU]
  change (Q (G ⁻¹' U)).toReal ≤ ε
  rw [hM]
  have hMain : Q (F ⁻¹' U)≤ENNReal.ofReal ε := by
    unfold Q
    rw [Measure.prod_apply (hF hU)]
    have hGeo : ∀ᵐ v ∂normalized s p H,
        calLaw μ g (Prod.mk v ⁻¹' (F ⁻¹' U))≤ENNReal.ofReal ε := by
      filter_upwards [normalized_carried_by_stateSpace s p _ hMax H] with v hv
      have hB := hSec ⟨v,hv⟩
      change (calLaw μ g (Prod.mk v ⁻¹' (F ⁻¹' U))).toReal≤ε at hB
      rw [←ENNReal.ofReal_toReal (measure_ne_top _ _)]
      exact ENNReal.ofReal_le_ofReal hB
    exact (lintegral_mono_ae hGeo).trans_eq (by rw [lintegral_const,measure_univ,mul_one])
  simpa only [ENNReal.toReal_ofReal hε] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top hMain

end MultiplicativeConvolutions.HaarTransportJointException
