import MultiplicativeConvolutions.OriginalCenterSurprisalAdapted
import MultiplicativeConvolutions.OriginalCalendarCenterDrift
import MultiplicativeConvolutions.CalendarCenterEntropyMeasurable
import MultiplicativeConvolutions.OriginalStoppedConditionalMean

/-! The conditional mean of the original calendar block entropy,
given all letters actually read so far, is bounded below by the
original entropy growth estimate minus the fixed center-grid cost. -/
noncomputable section
namespace MultiplicativeConvolutions.OriginalCalendarSurprisalDrift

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
open MultiplicativeConvolutions.OriginalCenterSurprisalMean
open MultiplicativeConvolutions.OriginalCenterSurprisalAdapted
open scoped Classical ENNReal ENNReal BigOperators ProbabilityTheory

variable {I J : Type*} [Fintype I] [Fintype J] {m : I→ℕ} {E : I→Set ℝ} {V : I→Type*}
  [∀ i,MeasurableSpace (V i)] [∀ i,MeasurableSingletonClass (V i)] [∀ i,Fintype (V i)]
  [∀ i,NeZero (m i)]
  (P : J→I→ℝ) (C : ∀ i,CodingData (E i) (m i)) (B : ℕ)
  (μ : ∀ i,Measure (Fin (m i))) [∀ i,IsProbabilityMeasure (μ i)] (g : ∀ i,Fin (m i)→V i)
  (e : ∀ i,V i→ℝ) {δ : ℝ} (hδ : 0<δ) (hE : ∀ i l,δ≤e i l)
  (s : ∀ i,Fin (m i)→ℝ) (hD : ∀ i j,δ≤clockDuration (s i) j)


omit [Fintype J] in
theorem centerBlockSurprisal_band (q t j : ℝ) (hq : 0<q) (hq₁ : q≤1)
    (c₀ : State I) (x : Path m) :
    0≤centerBlockSurprisal P C B μ g e hδ hE s hD q t j c₀ x ∧
      centerBlockSurprisal P C B μ g e hδ hE s hD q t j c₀ x≤blockWordLoss (I:=I) (δ:=δ) q j :=
  truncatedCenterSurprisal_band P C B μ g e hδ hE q j hq hq₁ _ _ _

attribute [local irreducible] truncatedCenterSurprisal centerCalEntropy
set_option maxHeartbeats 1100000 in
theorem centerBlockSurprisal_conditional_mean (q t j : ℝ) (hq : 0<q) (hq₁ : q≤1)
    (hAtom : ∀ i a,ENNReal.ofReal q≤μ i {a}) (c₀ : State I) :
    let Q := pathLaw μ
    Q[centerBlockSurprisal P C B μ g e hδ hE s hD q t j c₀|stopSigma s hδ hD c₀ t] =ᵐ[Q]
      (fun x=>∫ c,centerCalEntropy P C B μ g e hδ hE j (advance s hδ hD t c₀ x) c ∂calLaw μ g) := by
  intro Q
  let F (p : State I×Path m) := truncatedCenterSurprisal P C B μ g e hδ hE q j p.1
    (calendarPath g p.2) (flatLetters p.2)
  have hF : Measurable F := (measurable_truncatedCenterSurprisal P C B μ g e hδ hE q j).comp
    ((measurable_fst.prodMk ((measurable_calendarPath g).comp measurable_snd)).prodMk
      (measurable_flatLetters.comp measurable_snd))
  have hBand (p : State I×Path m) : 0≤F p ∧ F p≤blockWordLoss (I:=I) (δ:=δ) q j :=
    truncatedCenterSurprisal_band P C B μ g e hδ hE q j hq hq₁ _ _ _
  have h := next_stop_conditional_mean s hδ hD c₀ μ t F hF _ (fun p=>(hBand p).1) (fun p=>(hBand p).2)
  filter_upwards [h] with x hx
  change (Q[centerBlockSurprisal P C B μ g e hδ hE s hD q t j c₀|stopSigma s hδ hD c₀ t]) x=
    (∫ y,F (advance s hδ hD t c₀ x,y) ∂Q) at hx
  rw [hx]
  exact original_center_surprisal_expectation P C B μ g e hδ hE q j hq hq₁ hAtom _
    (actual_advance_nonnegativeDelay s hδ hD t c₀ x)

variable (hB : ∀ j,diameterBudget P C j≤B) (b : ∀ i,Fin (m i)→ℝ)
    (hMaps : ∀ i j z,((C i).S j).map z=b i j+s i j*z)
    (σ : ∀ i,V i→ℝ) (hde : ∀ i j,clockDuration (s i) j=e i (g i j))
    (hs : ∀ i j,s i j=σ i (g i j)) (hs₀ : ∀ i j,0 < |s i j|)

include hB hMaps hde hs hs₀ in
theorem centerBlockSurprisal_conditional_lower (q t j v : ℝ) (hq : 0<q) (hq₁ : q≤1)
    (hAtom : ∀ i j,ENNReal.ofReal q≤μ i {j}) (c₀ : State I)
    (hc : validSlope c₀) (hLow : ∀ x : Path m,v≤averageEntropy P C B μ g j (advance s hδ hD t c₀ x)) :
    let Q := pathLaw μ
    ∀ᵐ x ∂Q,v-centerCost J B≤
      (Q[centerBlockSurprisal P C B μ g e hδ hE s hD q t j c₀|stopSigma s hδ hD c₀ t]) x := by
  intro Q
  filter_upwards [centerBlockSurprisal_conditional_mean P C B μ g e hδ hE s hD q t j hq hq₁ hAtom c₀] with x hx
  rw [hx]
  let c₁ := advance s hδ hD t c₀ x
  have h' : validSlope c₁ := actual_advance_validSlope s hs₀ hδ hD t c₀ hc x
  have h₁ : ∀ i,0≤(c₁ i).1 := actual_advance_nonnegativeDelay s hδ hD t c₀ x
  exact (sub_le_sub_right (hLow x) _).trans
    (mean_center_lower P C B μ g e hδ hE hB b s hMaps σ hde hs hs₀ hD j c₁ h' h₁)

end MultiplicativeConvolutions.OriginalCalendarSurprisalDrift
