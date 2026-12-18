import MultiplicativeConvolutions.JointCalendarRunMeasurable
import MultiplicativeConvolutions.OriginalCenterBlockAzuma

/-! Fixed-readout lower-tail concentration for actual full calendar
entropy: a finite sum of original stopped center entropies controls
the real-depth full original label. -/
noncomputable section
namespace MultiplicativeConvolutions.OriginalCalendarSumTail

open Set Filter MeasureTheory ProbabilityTheory
open MultiplicativeConvolutions.DependentStoppedCalendarLaw
open MultiplicativeConvolutions.ActualClockRescaling
open MultiplicativeConvolutions.ActualRenewalState
open MultiplicativeConvolutions.ActualFreshCalendarAverage
open MultiplicativeConvolutions.CompactSubsystemCoding
open MultiplicativeConvolutions.ClockMatrixObservations
open MultiplicativeConvolutions.AveragedOriginalClockEntropy
open MultiplicativeConvolutions.OriginalClockBlockEntropy
open MultiplicativeConvolutions.CalendarBlockCenterEntropy
open MultiplicativeConvolutions.OriginalStoppedConditionalMean
open MultiplicativeConvolutions.OriginalCalendarCenterDrift
open MultiplicativeConvolutions.PathwiseCalendarEntropyBlock
open MultiplicativeConvolutions.CalendarBlockEntropySum
open MultiplicativeConvolutions.CalendarRunOriginalPath
open MultiplicativeConvolutions.OriginalCenterBlockAzuma
open MultiplicativeConvolutions.JointCalendarRunMeasurable
open scoped Classical ENNReal BigOperators

variable {I J : Type*} [Fintype I] [Fintype J] {m : I→ℕ} {E : I→Set ℝ} {V : I→Type*}
  [∀ i,MeasurableSpace (V i)] [∀ i,MeasurableSingletonClass (V i)] [∀ i,Fintype (V i)]
  [∀ i,NeZero (m i)]
  (P : J→I→ℝ) (C : ∀ i,CodingData (E i) (m i)) (B : ℕ) (hB : ∀ j,diameterBudget P C j≤B)
  (μ : ∀ i,Measure (Fin (m i))) [∀ i,IsProbabilityMeasure (μ i)] (g : ∀ i,Fin (m i)→V i)
  (e σ : ∀ i,V i→ℝ) {δ : ℝ} (hδ : 0<δ) (hE : ∀ i l,δ≤e i l)
  (s b : ∀ i,Fin (m i)→ℝ) (hD : ∀ i j,δ≤clockDuration (s i) j)
  (hMaps : ∀ i j z,((C i).S j).map z=b i j+s i j*z)
  (hde : ∀ i j,clockDuration (s i) j=e i (g i j)) (hs : ∀ i j,s i j=σ i (g i j))
  (hs₀ : ∀ i j,0 < |s i j|)


include hde hs in
theorem centerEntropySum_original_path (r : ℝ) (hr : 0≤r) (c₀ : State I)
    (hDelay : ∀ i,0≤(c₀ i).1) (N : ℕ) (x : Path m) :
    centerEntropySum e σ hδ hE P C B μ g r N (c₀,calendarPath g x)=
      ∑ i∈Finset.range N,centerBlockReading P C B μ g e hδ hE s hD ((i:ℝ)*r) r c₀ x := by
  unfold centerEntropySum
  apply Finset.sum_congr rfl
  intro i _
  rw [calendarRun_actual_path s hδ hD g e σ hE hde hs r hr i c₀ x hDelay]
  rfl

omit [Fintype J] [∀ i,MeasurableSingletonClass (V i)] [∀ i,Fintype (V i)] [∀ i,NeZero (m i)] in
theorem calLaw_real_preimage (U : Set (Flat V)) (hU : MeasurableSet U) :
    (calLaw μ g).real U=(pathLaw μ).real (calendarPath g ⁻¹' U) := by
  unfold Measure.real
  have hMap : (pathLaw μ).map (calendarPath g)=calLaw μ g := calendarPath_map_eq_prior μ g
  rw [←hMap,Measure.map_apply (measurable_calendarPath g) hU]

set_option maxHeartbeats 1000000 in
include hB hMaps hde hs hs₀ in
theorem centerEntropySum_lower_tail (r : ℝ) (hr : 0≤r) (a η : ℝ) (hη : 0≤η)
    (c₀ : State I) (hc : validSlope c₀) (hDelay : ∀ i,0≤(c₀ i).1)
    (hLow : ∀ (i : ℕ) (x : Path m),
      a≤averageEntropy P C B μ g r (advance s hδ hD ((i:ℝ)*r) c₀ x)) (N : ℕ) :
    (calLaw μ g).real {c | centerEntropySum e σ hδ hE P C B μ g r N (c₀,c)≤(a-centerCost J B-η)*N}≤
      Real.exp (-(η*N)^2/(2*N*(logGridSize J B r+1)^2)) := by
  let T := (a-centerCost J B-η)*(N:ℝ)
  let f := centerEntropySum e σ hδ hE P C B μ g r N
  let U : Set (Flat V) := {c|f (c₀,c)≤T}
  have hU : MeasurableSet U := measurableSet_le
    ((centerEntropySum_measurable e σ hδ hE P C B μ g r N).comp
      (measurable_const.prodMk measurable_id)) measurable_const
  change (calLaw μ g).real U≤_
  rw [calLaw_real_preimage μ g U hU]
  have hEq : calendarPath g ⁻¹' U={x | (∑ i∈Finset.range N,
      centerBlockReading P C B μ g e hδ hE s hD ((i:ℝ)*r) r c₀ x)≤T} := by
    ext x
    change centerEntropySum e σ hδ hE P C B μ g r N (c₀,calendarPath g x)≤T ↔ _
    rw [centerEntropySum_original_path P C B μ g e σ hδ hE s hD hde hs r hr c₀ hDelay N x]
    rfl
  rw [hEq]
  exact center_readings_azuma P C B hB μ g e σ hδ hE s b hD hMaps hde hs hs₀ r hr a η hη c₀ hc hDelay hLow N

end MultiplicativeConvolutions.OriginalCalendarSumTail
