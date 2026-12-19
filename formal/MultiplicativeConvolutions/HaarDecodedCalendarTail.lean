import MultiplicativeConvolutions.HaarCalendarTailEvent
/-! The physical tail state and remaining calendar have the original
joint Haar/prior law as a measurable pair of random variables. -/
noncomputable section
namespace MultiplicativeConvolutions.HaarDecodedCalendarTail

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
open MultiplicativeConvolutions.JointClockMeasurability

def decodeClock (c : State I) : clockGroup s :=
  if h : decodeState c∈clockGroup s then ⟨decodeState c,h⟩ else 0

omit [∀ i,MeasurableSingletonClass (V i)] [∀ i,Fintype (V i)] [∀ i,NeZero (m i)] in
theorem measurable_decodeClock : Measurable (decodeClock s) :=
  (Measurable.dite measurable_id measurable_const (isClosed_clockGroup s).measurableSet).comp measurable_decodeState

omit [Fintype I] [∀ i,MeasurableSingletonClass (V i)] [∀ i,Fintype (V i)] [∀ i,NeZero (m i)] in
theorem decodeClock_embed (v : clockGroup s) : decodeClock s (embedState v.val)=v := by
  unfold decodeClock
  rw [decode_embed,dif_pos v.property]

def decodeCalendarPair (z : State I×Flat V) : clockGroup s×Flat V :=
  (decodeClock s z.1,z.2)

omit [∀ i,MeasurableSingletonClass (V i)] [∀ i,Fintype (V i)] [∀ i,NeZero (m i)] in
theorem measurable_decodeCalendarPair : Measurable (decodeCalendarPair (V:=V) s) :=
  ((measurable_decodeClock s).comp measurable_fst).prodMk measurable_snd

omit [(i : I) → MeasurableSpace (V i)] [Fintype I] [∀ i,MeasurableSingletonClass (V i)] [∀ i,Fintype (V i)] [∀ i,NeZero (m i)] in
theorem decoded_physicalCalendarPair : decodeCalendarPair (V:=V) s ∘ physicalCalendarPair s=id := by
  funext z
  exact Prod.ext (decodeClock_embed s z.1) rfl

set_option maxHeartbeats 1300000 in
include hde hs hs₀ hp hp1 hμ hD hL in
theorem haar_decoded_calendar_step_joint_law (t : ℝ) (ht : 0≤t) :
    let Q := (normalized s p H).prod (calLaw μ g)
    Q.map (decodeCalendarPair s ∘ calendarStep e σ hδ hE t ∘ physicalCalendarPair s)=Q := by
  intro Q
  let F := physicalCalendarPair (V:=V) s
  let G := calendarStep e σ hδ hE t ∘ F
  have hF : Measurable F := measurable_physicalCalendarPair s
  have hG : Measurable G := (joint_calendarStep_measurable e σ hδ hE
    (fun _=>measurable_of_countable _) (fun _=>measurable_of_countable _) t).comp hF
  change Q.map (decodeCalendarPair s ∘ G)=Q
  rw [←Measure.map_map (measurable_decodeCalendarPair s) hG,
    haar_calendarStep_preserves_joint_law μ g s e σ hδ hD hE hde hs hs₀ p hp hp1 hμ H hL t ht,
    Measure.map_map (measurable_decodeCalendarPair s) hF,decoded_physicalCalendarPair,Measure.map_id]

end MultiplicativeConvolutions.HaarDecodedCalendarTail
