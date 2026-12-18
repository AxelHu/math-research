import MultiplicativeConvolutions.CalendarSurprisalCodeSum
import MultiplicativeConvolutions.OriginalCenterSurprisalAzuma
import MultiplicativeConvolutions.CompactCalendarBlockConcentration
import MultiplicativeConvolutions.OriginalCenterSurprisalAdapted
import MultiplicativeConvolutions.JointCalendarRunMeasurable
import MultiplicativeConvolutions.CalendarRunOriginalPath
import MultiplicativeConvolutions.OriginalCenterReadingAdapted
import MultiplicativeConvolutions.OriginalCenterSurprisalMean
import MultiplicativeConvolutions.CenterSurprisalPrefix
import MultiplicativeConvolutions.OriginalCalendarCenterDrift
import MultiplicativeConvolutions.CalendarCenterFinitePrefix

/-! The realized entropy of one clock block is already measurable
after that block stops. Longer unobserved calendars cannot change it. -/
noncomputable section
namespace MultiplicativeConvolutions.OriginalCalendarRemovedMass

open Set Filter MeasureTheory ProbabilityTheory
open MultiplicativeConvolutions.DependentStoppedCalendarLaw
open MultiplicativeConvolutions.ActualAffineCalendarCoding
open MultiplicativeConvolutions.ClockMatrixObservations
open MultiplicativeConvolutions.OriginalStoppedConditionalMean
open MultiplicativeConvolutions.AveragedOriginalClockEntropy
open MultiplicativeConvolutions.DependentCalendarActualCut
open MultiplicativeConvolutions.ActualClockRescaling
open MultiplicativeConvolutions.ActualRenewalState
open MultiplicativeConvolutions.ActualFreshCalendarAverage
open MultiplicativeConvolutions.CompactSubsystemCoding
open MultiplicativeConvolutions.FirstClockCut
open MultiplicativeConvolutions.RevealedClockDeterminesStop
open MultiplicativeConvolutions.RenewalCutSemigroup
open MultiplicativeConvolutions.StoppedCylinders
open MultiplicativeConvolutions.DependentShiftedCuts
open MultiplicativeConvolutions.CalendarBlockCenterEntropy
open MultiplicativeConvolutions.CalendarCenterFinitePrefix
open MultiplicativeConvolutions.OriginalStoppedKeyFiltration
open MultiplicativeConvolutions.OriginalCalendarCenterDrift
open MultiplicativeConvolutions.OriginalCenterReadingAdapted
open MultiplicativeConvolutions.OriginalCenterSurprisalMean
open MultiplicativeConvolutions.CalendarCenterRealizedMass
open MultiplicativeConvolutions.CenterSurprisalPrefix
open MultiplicativeConvolutions.OriginalCenterSurprisalAdapted
open MultiplicativeConvolutions.CalendarCenterSurprisalBound
open MultiplicativeConvolutions.JointCalendarRunMeasurable
open MultiplicativeConvolutions.CalendarRunOriginalPath
open MultiplicativeConvolutions.CalendarBlockEntropySum
open MultiplicativeConvolutions.CalendarInformationBounds
open MultiplicativeConvolutions.OriginalCenterSurprisalAzuma
open MultiplicativeConvolutions.CalendarSurprisalCodeSum
open MultiplicativeConvolutions.CompactCalendarBlockConcentration
open MultiplicativeConvolutions.PathwiseCalendarEntropyBlock
open MultiplicativeConvolutions.IndependentCalendarPosterior
open scoped Classical ENNReal BigOperators

variable {I J : Type*} [Fintype I] [Fintype J] {m : I→ℕ} {E : I→Set ℝ} {V : I→Type*}
  [∀ i,MeasurableSpace (V i)] [∀ i,MeasurableSingletonClass (V i)] [∀ i,Fintype (V i)]
  [∀ i,NeZero (m i)]
  (P : J→I→ℝ) (C : ∀ i,CodingData (E i) (m i)) (B : ℕ)
  (μ : ∀ i,Measure (Fin (m i))) [∀ i,IsProbabilityMeasure (μ i)] (g : ∀ i,Fin (m i)→V i)
  (e : ∀ i,V i→ℝ) {δ : ℝ} (hδ : 0<δ) (hE : ∀ i l,δ≤e i l)
  (s : ∀ i,Fin (m i)→ℝ) (hD : ∀ i j,δ≤clockDuration (s i) j)
  (hde : ∀ i j,clockDuration (s i) j=e i (g i j))



variable (σ : ∀ i,V i→ℝ) (hs : ∀ i j,s i j=σ i (g i j))


def goodCalendarCodes (r : ℝ) (N : ℕ) (a : ℝ) (c₀ : State I) :
    Set (Flat V×Letters m) :=
  {p | supportedCalendar μ g p.1 ∧
    a≤calendarSurprisalSum P C B μ g e hδ hE σ r N ((c₀,p.1),p.2)}

theorem measurableSet_goodCalendarCodes (r : ℝ) (N : ℕ) (a : ℝ) (c₀ : State I) :
    MeasurableSet (goodCalendarCodes P C B μ g e hδ hE σ r N a c₀) := by
  let S := calendarSurprisalSum P C B μ g e hδ hE σ r N
  have hS : Measurable (fun p : Flat V×Letters m=>S ((c₀,p.1),p.2)) :=
    (measurable_calendarSurprisalSum P C B μ g e hδ hE σ r N).comp
      ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  have hCal : MeasurableSet {c : Flat V | supportedCalendar μ g c} :=
    measurableSet_supportedCalendar μ g
  exact (measurable_fst hCal).inter (measurableSet_le measurable_const hS)

omit [∀ i,NeZero (m i)] in
theorem removedCalendarCodes_exact (G : Set (Flat V×Letters m)) (hG : MeasurableSet G) :
    (∫⁻ cal,productPosterior (fun p : I×ℕ=>μ p.1) (fun p=>g p.1) cal
      {x | (cal,x)∉G} ∂calLaw μ g) =
      pathLaw μ {x | (calendarPath g x,flatLetters x)∉G} := by
  let K := productPosterior (fun p : I×ℕ=>μ p.1) (fun p=>g p.1)
  let F (x : Path m) := (calendarPath g x,flatLetters x)
  have hF : Measurable F := (measurable_calendarPath g).prodMk measurable_flatLetters
  have hEq : (pathLaw μ).map F=(calLaw μ g) ⊗ₘ K := actual_calendar_letter_disintegration μ g
  change (∫⁻ cal,K cal (Prod.mk cal ⁻¹' Gᶜ) ∂calLaw μ g)=pathLaw μ (F ⁻¹' Gᶜ)
  rw [←Measure.compProd_apply hG.compl,←hEq,Measure.map_apply hF hG.compl]

variable (hB : ∀ j,diameterBudget P C j≤B) (b : ∀ i,Fin (m i)→ℝ)
  (hMaps : ∀ i j z,((C i).S j).map z=b i j+s i j*z)
  (hs₀ : ∀ i j,0 < |s i j|)

set_option maxHeartbeats 1500000 in
include hMaps hB hde hs hs₀ in
theorem removedCalendarCodes_azuma (q r : ℝ) (hr : 0≤r) (a η : ℝ) (hη : 0≤η)
    (hq : 0<q) (hq₁ : q≤1) (hAtom : ∀ i j,ENNReal.ofReal q≤μ i {j})
    (c₀ : State I) (hc : validSlope c₀) (hDelay : ∀ i,0≤(c₀ i).1)
    (hLow : ∀ (i : ℕ) (x : Path m),
      a≤averageEntropy P C B μ g r (advance s hδ hD ((i:ℝ)*r) c₀ x))
    (N : ℕ) (T : ℝ) (hT : T≤(a-centerCost J B-η)*(N:ℝ)) :
    let G := goodCalendarCodes P C B μ g e hδ hE σ r N T c₀
    (∫⁻ cal,productPosterior (fun p : I×ℕ=>μ p.1) (fun p=>g p.1) cal
      {x | (cal,x)∉G} ∂calLaw μ g).toReal≤
      Real.exp (-(η*N)^2/(2*N*(blockWordLoss (I:=I) (δ:=δ) q r+1)^2)) := by
  intro G
  let P₀ := pathLaw μ
  have hG : MeasurableSet G := measurableSet_goodCalendarCodes P C B μ g e hδ hE σ r N T c₀
  rw [removedCalendarCodes_exact μ g G hG]
  have hMap : P₀.map (calendarPath g)=calLaw μ g := calendarPath_map_eq_prior μ g
  have hP : MeasurePreserving (calendarPath g) P₀ (calLaw μ g) := ⟨measurable_calendarPath g,hMap⟩
  have hSup : ∀ᵐ x ∂P₀,supportedCalendar μ g (calendarPath g x) :=
    hP.quasiMeasurePreserving.ae (supportedCalendar_ae μ g)
  let Z (i : ℕ) := centerBlockSurprisal P C B μ g e hδ hE s hD q ((i:ℝ)*r) r c₀
  have hSub : ∀ᵐ x ∂P₀,(calendarPath g x,flatLetters x)∉G→
      (∑ i∈Finset.range N,Z i x)≤(a-centerCost J B-η)*(N:ℝ) := by
    filter_upwards [hSup] with x hx h
    have h' : calendarSurprisalSum P C B μ g e hδ hE σ r N ((c₀,calendarPath g x),flatLetters x)<T := by
      apply lt_of_not_ge
      exact fun hT'=>h ⟨hx,hT'⟩
    rw [original_calendarSurprisalSum P C B μ g e hδ hE s hD hde σ hs q r hr hq hq₁ hAtom N c₀ x hDelay] at h'
    exact h'.le.trans hT
  exact (ENNReal.toReal_mono (measure_ne_top P₀ _) (measure_mono_ae hSub)).trans
    (center_surprisal_azuma P C B hB μ g e σ hδ hE s b hD hMaps hde hs hs₀ q r hr a η hη
      hq hq₁ hAtom c₀ hc hDelay hLow N)

end MultiplicativeConvolutions.OriginalCalendarRemovedMass
