import MultiplicativeConvolutions.CalendarCenterEntropyMeasurable
import MultiplicativeConvolutions.OriginalStoppedConditionalMean

/-! The conditional mean of the original calendar block entropy,
given all letters actually read so far, is bounded below by the
original entropy growth estimate minus the fixed center-grid cost. -/
noncomputable section
namespace MultiplicativeConvolutions.OriginalCalendarCenterDrift

open Set Filter MeasureTheory ProbabilityTheory
open MultiplicativeConvolutions.DependentStoppedCalendarLaw
open MultiplicativeConvolutions.ActualClockRescaling
open MultiplicativeConvolutions.ActualRenewalState
open MultiplicativeConvolutions.ActualFreshCalendarAverage
open MultiplicativeConvolutions.CompactSubsystemCoding
open MultiplicativeConvolutions.ClockMatrixObservations
open MultiplicativeConvolutions.AveragedOriginalClockEntropy
open MultiplicativeConvolutions.CalendarBlockCenterEntropy
open MultiplicativeConvolutions.CalendarCenterEntropyMeasurable
open MultiplicativeConvolutions.OriginalStoppedKeyFiltration
open MultiplicativeConvolutions.OriginalStoppedConditionalMean
open scoped Classical ENNReal BigOperators ProbabilityTheory

variable {I J : Type*} [Fintype I] [Fintype J] {m : I→ℕ} {E : I→Set ℝ} {V : I→Type*}
  [∀ i,MeasurableSpace (V i)] [∀ i,MeasurableSingletonClass (V i)] [∀ i,Fintype (V i)]
  [∀ i,NeZero (m i)]
  (P : J→I→ℝ) (C : ∀ i,CodingData (E i) (m i)) (B : ℕ)
  (μ : ∀ i,Measure (Fin (m i))) [∀ i,IsProbabilityMeasure (μ i)] (g : ∀ i,Fin (m i)→V i)
  (e : ∀ i,V i→ℝ) {δ : ℝ} (hδ : 0<δ) (hE : ∀ i l,δ≤e i l)
  (s : ∀ i,Fin (m i)→ℝ) (hD : ∀ i j,δ≤clockDuration (s i) j)

def centerBlockReading (t j : ℝ) (c₀ : State I) (x : Path m) : ℝ :=
  centerCalEntropy P C B μ g e hδ hE j (advance s hδ hD t c₀ x)
    (calendarPath g (unused s hδ hD t c₀ x))

theorem centerBlockReading_band (t j : ℝ) (c₀ : State I) (x : Path m) :
    0≤centerBlockReading P C B μ g e hδ hE s hD t j c₀ x ∧
      centerBlockReading P C B μ g e hδ hE s hD t j c₀ x≤logGridSize J B j :=
  centerCalEntropy_band P C B μ g e hδ hE j _ _

attribute [local irreducible] centerCalEntropy
set_option maxHeartbeats 1000000 in
theorem centerBlockReading_conditional_mean (t j : ℝ) (c₀ : State I) :
    let Q := pathLaw μ
    Q[centerBlockReading P C B μ g e hδ hE s hD t j c₀|stopSigma s hδ hD c₀ t] =ᵐ[Q]
      (fun x=>∫ c,centerCalEntropy P C B μ g e hδ hE j (advance s hδ hD t c₀ x) c ∂calLaw μ g) := by
  intro Q
  let F (q : State I×Path m) := centerCalEntropy P C B μ g e hδ hE j q.1 (calendarPath g q.2)
  let obs (p : State I×Flat V) := centerCalEntropy P C B μ g e hδ hE j p.1 p.2
  let pair (q : State I×Path m) := (q.1,calendarPath g q.2)
  have hObs : Measurable obs := measurable_centerCalEntropy P C B μ g e hδ hE j
  have hPair : Measurable pair :=
    measurable_fst.prodMk ((measurable_calendarPath g).comp measurable_snd)
  have hF : Measurable F := hObs.comp hPair
  have h₀ (q : State I×Path m) : 0≤F q :=
    (centerCalEntropy_band P C B μ g e hδ hE j q.1 (calendarPath g q.2)).1
  have hB' (q : State I×Path m) : F q≤logGridSize J B j :=
    (centerCalEntropy_band P C B μ g e hδ hE j q.1 (calendarPath g q.2)).2
  have h := next_stop_conditional_mean s hδ hD c₀ μ t F hF _ h₀ hB'
  filter_upwards [h] with x hx
  change (Q[centerBlockReading P C B μ g e hδ hE s hD t j c₀|stopSigma s hδ hD c₀ t]) x=
    (∫ y,F (advance s hδ hD t c₀ x,y) ∂Q) at hx
  have hMap : Q.map (calendarPath g)=calLaw μ g := calendarPath_map_eq_prior μ g
  rw [hx,←hMap]
  symm
  exact integral_map (measurable_calendarPath g).aemeasurable
    ((measurable_centerCalEntropy P C B μ g e hδ hE j).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable

variable (hB : ∀ j,diameterBudget P C j≤B) (b : ∀ i,Fin (m i)→ℝ)
    (hMaps : ∀ i j z,((C i).S j).map z=b i j+s i j*z)
    (σ : ∀ i,V i→ℝ) (hde : ∀ i j,clockDuration (s i) j=e i (g i j))
    (hs : ∀ i j,s i j=σ i (g i j)) (hs₀ : ∀ i j,0 < |s i j|)

include hB hMaps hde hs hs₀ in
theorem centerBlockReading_conditional_lower (t j v : ℝ) (c₀ : State I)
    (hc : validSlope c₀) (hLow : ∀ x : Path m,v≤averageEntropy P C B μ g j (advance s hδ hD t c₀ x)) :
    let Q := pathLaw μ
    ∀ᵐ x ∂Q,v-centerCost J B≤
      (Q[centerBlockReading P C B μ g e hδ hE s hD t j c₀|stopSigma s hδ hD c₀ t]) x := by
  intro Q
  filter_upwards [centerBlockReading_conditional_mean P C B μ g e hδ hE s hD t j c₀] with x hx
  rw [hx]
  let c₁ := advance s hδ hD t c₀ x
  have h' : validSlope c₁ := actual_advance_validSlope s hs₀ hδ hD t c₀ hc x
  have h₁ : ∀ i,0≤(c₁ i).1 := actual_advance_nonnegativeDelay s hδ hD t c₀ x
  exact (sub_le_sub_right (hLow x) _).trans
    (mean_center_lower P C B μ g e hδ hE hB b s hMaps σ hde hs hs₀ hD j c₁ h' h₁)

end MultiplicativeConvolutions.OriginalCalendarCenterDrift
