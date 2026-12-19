import MultiplicativeConvolutions.ActualPrefixChannelLaw
import MultiplicativeConvolutions.ShiftedActualCalendarInformation
import MultiplicativeConvolutions.CalendarGeometryHit
import MultiplicativeConvolutions.OriginalPointwiseDisplacementDeficit
import MultiplicativeConvolutions.FineDisplacementDetection

/-! The actual shifted grid information about a stopped prefix
is the information of the channel with shared original suffix and
prefix-specific deterministic translations. -/
noncomputable section
namespace MultiplicativeConvolutions.OriginalShiftedPrefixChannel
open MeasureTheory Filter Set ProbabilityTheory
open MultiplicativeConvolutions.CompactSubsystemCoding
open MultiplicativeConvolutions.ActualClockRescaling
open MultiplicativeConvolutions.StoppedPrefixGridInformation
open MultiplicativeConvolutions.ActualAffineCalendarCoding
open MultiplicativeConvolutions.ActualRenewalState
open MultiplicativeConvolutions.DependentStoppedCalendarLaw
open MultiplicativeConvolutions.DependentCalendarActualCut
open MultiplicativeConvolutions.IndependentCalendarPosterior
open MultiplicativeConvolutions.FiniteCalendarFiberKernel
open MultiplicativeConvolutions.FiniteGridObservationEntropy
open MultiplicativeConvolutions.ClockMatrixObservations
open MultiplicativeConvolutions.OriginalClockBlockEntropy
open MultiplicativeConvolutions.PathwiseCalendarEntropyBlock
open MultiplicativeConvolutions.CalendarGeometryHit
open MultiplicativeConvolutions.ActualFiniteInformationMeasurable
open MultiplicativeConvolutions.ShiftedActualCalendarInformation
open MultiplicativeConvolutions.ActualPrefixChannelLaw
open MultiplicativeConvolutions.WeightedJumpChannel
open MultiplicativeConvolutions.FineDisplacementDetection
open scoped Classical BigOperators ENNReal

variable {I J : Type*} [Fintype I] [Fintype J] {m : I→ℕ} {E : I→Set ℝ} {V : I→Type*}
  [∀ i,MeasurableSpace (V i)] [∀ i,MeasurableSingletonClass (V i)] [∀ i,Fintype (V i)] [∀ i,NeZero (m i)]
  (P : J→I→ℝ) (C : ∀ i,CodingData (E i) (m i)) (B : ℕ)
  (μ : ∀ i,Measure (Fin (m i))) [∀ i,IsProbabilityMeasure (μ i)] (g : ∀ i,Fin (m i)→V i)
  (e σ : ∀ i,V i→ℝ) {δ : ℝ} (hδ : 0<δ) (hE : ∀ i l,δ≤e i l)
  (s b : ∀ i,Fin (m i)→ℝ) (hD : ∀ i j,δ≤clockDuration (s i) j)
  (hMaps : ∀ i j z,((C i).S j).map z=b i j+s i j*z)
  (hde : ∀ i j,clockDuration (s i) j=e i (g i j)) (hs : ∀ i j,s i j=σ i (g i j))

def stoppedPrefixWeight (k : I→ℕ) (cal : Flat V) (w : Prefix k (fun i=>Fin (m i))) : ℝ :=
  ((Measure.infinitePi (fun p : Σ i,Fin (k i)=>atomKernel (μ p.1) (g p.1) (cal (p.1,p.2.val)))) {w}).toReal

def translatedPrefixCenter (v : State I) (τ t : ℝ) {k : I→ℕ}
    (w : Prefix k (fun i=>Fin (m i))) (j : J) : ℝ :=
  Real.exp (τ+t)*matrixRead P (centerFromWord C v (n:=k) w) j

def originalJumpTailLaw (v : State I) (cal : Flat V) (τ t : ℝ) : Measure (J→ℝ) :=
  let k := calCut e hδ hE τ (fun i=>(v i).1) cal
  let Q := productPosterior (fun p : I×ℕ=>μ p.1) (fun p=>g p.1) (rest k cal)
  Q.map (fun x j=>Real.exp t*obs P C (nextCalState e σ hδ hE τ v cal) x j)

set_option maxHeartbeats 1600000 in
include hD hMaps hde hs in
theorem original_shifted_prefix_eq_channel (τ t u : ℝ) (v : State I) (cal : Flat V)
    (hc : supportedCalendar μ g cal) (ξ : J→ℝ) :
    let k := calCut e hδ hE τ (fun i=>(v i).1) cal
    let p := stoppedPrefixWeight μ g k cal
    let Q := originalJumpTailLaw P C μ g e σ hδ hE v cal τ t
    let a := translatedPrefixCenter P C v τ t (k:=k)
    shiftedCalInfo P C B μ g e hδ hE τ (τ+t+u) ξ v cal=
      channelInformation p
        (fun w=>obsWeight Q (shiftedFineLabel (radius B (τ+t+u)+1) (Real.exp u) (a w) ξ)) := by
  intro k p Q a
  let V₁ := nextCalState e σ hδ hE τ v cal
  let κ : Kernel (Flat V) (Letters m) := productPosterior (fun p : I×ℕ=>μ p.1) (fun p=>g p.1)
  let W : Measure (Prefix k (fun i=>Fin (m i))) := Measure.infinitePi
    (fun p : Σ i,Fin (k i)=>atomKernel (μ p.1) (g p.1) (cal (p.1,p.2.val)))
  let R := κ (rest k cal)
  let Y (x : Letters m) (j : J) := Real.exp t*obs P C V₁ x j
  let r := radius B (τ+t+u)+1
  let G (w : Prefix k (fun i=>Fin (m i))) := shiftedFineLabel r (Real.exp u) (a w) ξ ∘ Y
  let F (x : Letters m) := floorWord r (fun j=>Real.exp (τ+t+u)*obs P C v x j+ξ j)
  have hY : Measurable Y := measurable_pi_lambda _ fun j=> measurable_const.mul
    (((measurable_pi_apply j).comp (measurable_obs P C)).comp (measurable_const.prodMk measurable_id))
  have hF : Measurable F := (measurable_floorWord _).comp (measurable_pi_lambda _ fun j=>
    (measurable_const.mul (((measurable_pi_apply j).comp (measurable_obs P C)).comp
      (measurable_const.prodMk measurable_id))).add measurable_const)
  have hG (w) : Measurable (G w) := (measurable_shiftedFineLabel r _ _ _).comp hY
  have hSplit : (κ cal).map (fun x : Letters m=>(pre k x,rest k x))=W.prod R :=
    dependent_stopped_posterior_split μ g (fun _=>k) cal
  haveI : IsProbabilityMeasure W := inferInstanceAs <| IsProbabilityMeasure (Measure.infinitePi _)
  haveI : IsProbabilityMeasure R := inferInstanceAs <| IsProbabilityMeasure (κ _)
  have hObs := supported_calendar_observation_split P C μ g e σ hδ hE s b hMaps hde hs hD τ v cal hc
  have hEq : ∀ᵐ x ∂κ cal,F x=G (pre k x) (rest k x) := by
    filter_upwards [hObs] with x hx
    unfold F G shiftedFineLabel
    congr 1
    funext j
    rw [hx j,Real.exp_add (τ+t) u,Real.exp_add τ t,Real.exp_neg]
    unfold Y a translatedPrefixCenter
    simp only [Real.exp_add]
    field_simp
    ring
  have hI := prefix_information_eq_channel (κ cal) (pre k) (measurable_pre k) (rest k)
    (measurable_rest k) W R hSplit F hF G hG hEq
  change finiteInformation (κ cal) (pre k) F=_
  rw [hI]
  congr 1
  funext w l
  change (R ((shiftedFineLabel r (Real.exp u) (a w) ξ ∘ Y) ⁻¹' {l})).toReal =
    ((R.map Y) ((shiftedFineLabel r (Real.exp u) (a w) ξ) ⁻¹' {l})).toReal
  rw [Measure.map_apply hY (measurable_shiftedFineLabel r _ _ _ (measurableSet_singleton l))]
  rfl

end MultiplicativeConvolutions.OriginalShiftedPrefixChannel
