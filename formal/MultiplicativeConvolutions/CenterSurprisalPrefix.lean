import MultiplicativeConvolutions.CalendarCenterSurprisalBound
import MultiplicativeConvolutions.CalendarCenterRealizedMass
import MultiplicativeConvolutions.PrefixPosteriorPositive
import MultiplicativeConvolutions.CalendarInformationBounds
import MultiplicativeConvolutions.CalendarCenterEntropyMeasurable
import MultiplicativeConvolutions.CalendarCenterFinitePrefix
import MultiplicativeConvolutions.CalendarBlockCenterEntropy
import MultiplicativeConvolutions.ActualFiniteInformationMeasurable
import MultiplicativeConvolutions.AveragedOriginalClockEntropy

/-! Joint measurability and the mean lower bound for the finite
stopped-center entropy of the original revealed clock block. -/
noncomputable section
namespace MultiplicativeConvolutions.CenterSurprisalPrefix

open Set Filter MeasureTheory ProbabilityTheory
open MultiplicativeConvolutions.IndependentCalendarPosterior
open MultiplicativeConvolutions.DependentStoppedCalendarLaw
open MultiplicativeConvolutions.DependentCalendarActualCut
open MultiplicativeConvolutions.ActualAffineCalendarCoding
open MultiplicativeConvolutions.ActualClockRescaling
open MultiplicativeConvolutions.ActualRenewalState
open MultiplicativeConvolutions.ActualFreshCalendarAverage
open MultiplicativeConvolutions.ClockMatrixObservations
open MultiplicativeConvolutions.CompactSubsystemCoding
open MultiplicativeConvolutions.ConditionalGridEntropy
open MultiplicativeConvolutions.ShiftAveragedEntropyContinuity
open MultiplicativeConvolutions.FiniteGridObservationEntropy
open MultiplicativeConvolutions.OriginalClockBlockEntropy
open MultiplicativeConvolutions.AveragedOriginalClockEntropy
open MultiplicativeConvolutions.CalendarBlockCenterEntropy
open MultiplicativeConvolutions.ActualFiniteInformationMeasurable
open MultiplicativeConvolutions.CalendarCenterFinitePrefix
open MultiplicativeConvolutions.CalendarCenterRealizedMass
open MultiplicativeConvolutions.PrefixPosteriorPositive
open MultiplicativeConvolutions.CalendarInformationBounds
open MultiplicativeConvolutions.CalendarCenterSurprisalBound
open MultiplicativeConvolutions.FirstClockCut
open scoped Classical ENNReal BigOperators

variable {I J : Type*} [Fintype I] [Fintype J] {m : I→ℕ} {E : I→Set ℝ} {V : I→Type*}
  [∀ i,MeasurableSpace (V i)] [∀ i,MeasurableSingletonClass (V i)] [∀ i,Fintype (V i)]
  [∀ i,NeZero (m i)]
  (P : J→I→ℝ) (C : ∀ i,CodingData (E i) (m i)) (B : ℕ)
  (μ : ∀ i,Measure (Fin (m i))) [∀ i,IsProbabilityMeasure (μ i)] (g : ∀ i,Fin (m i)→V i)
  (e : ∀ i,V i→ℝ) {δ : ℝ} (hδ : 0<δ) (hE : ∀ i l,δ≤e i l)




omit [∀ i,MeasurableSpace (V i)] [∀ i,MeasurableSingletonClass (V i)] [∀ i,Fintype (V i)] in
omit [Fintype I] in
theorem center_same_cut (t : ℝ) (c₀ : State I) (c c' : Flat V)
    (hEq : ∀ i j,j<calCut e hδ hE t (fun i=>(c₀ i).1) c i→c (i,j)=c' (i,j)) :
    calCut e hδ hE t (fun i=>(c₀ i).1) c'=
      calCut e hδ hE t (fun i=>(c₀ i).1) c := by
  funext i
  exact firstCut_prefix_invariant (e i) hδ (hE i) _ (hEq i)

theorem centerMass_depends_on_prefix (t : ℝ) (c₀ : State I) (c c' : Flat V)
    (a : GridWord J (radius B t))
    (hEq : ∀ i j,j<calCut e hδ hE t (fun i=>(c₀ i).1) c i→c (i,j)=c' (i,j)) :
    centerCalendarMass P C B μ g e hδ hE t c₀ c a=
      centerCalendarMass P C B μ g e hδ hE t c₀ c' a := by
  let k := calCut e hδ hE t (fun i=>(c₀ i).1) c
  have hk := center_same_cut e hδ hE t c₀ c c' hEq
  have hP : prefixPosterior μ g k c=prefixPosterior μ g k c' := by
    unfold prefixPosterior
    congr 1
    funext p
    rw [hEq p.1 p.2.val p.2.isLt]
  rw [centerCalendarMass_eq_prefix P C B μ g e hδ hE t c₀ c a,
      centerCalendarMass_eq_prefix P C B μ g e hδ hE t c₀ c' a]
  rw [hk]
  change obsWeight (prefixPosterior μ g k c) (centerLabel P C B t c₀ k) a=
    obsWeight (prefixPosterior μ g k c') (centerLabel P C B t c₀ k) a
  rw [hP]

theorem centerSurprisal_depends_on_prefix (t : ℝ) (c₀ : State I) (c c' : Flat V) (x y : Letters m)
    (hEq : ∀ i j,j<calCut e hδ hE t (fun i=>(c₀ i).1) c i→c (i,j)=c' (i,j))
    (hxy : ∀ i j,j<calCut e hδ hE t (fun i=>(c₀ i).1) c i→x (i,j)=y (i,j)) :
    centerSurprisal P C B μ g e hδ hE t c₀ c x =
      centerSurprisal P C B μ g e hδ hE t c₀ c' y := by
  let k := calCut e hδ hE t (fun i=>(c₀ i).1) c
  have hk := center_same_cut e hδ hE t c₀ c c' hEq
  have hw : pre k x=pre k y := by
    funext p
    exact hxy p.1 p.2.val p.2.isLt
  have hL : centerCalendarLabel P C B e hδ hE t c₀ c x=
      centerCalendarLabel P C B e hδ hE t c₀ c' y := by
    unfold centerCalendarLabel
    rw [hk]
    exact congrArg (centerLabel P C B t c₀ k) hw
  unfold centerSurprisal
  rw [hL,centerMass_depends_on_prefix P C B μ g e hδ hE t c₀ c c' _ hEq]

end MultiplicativeConvolutions.CenterSurprisalPrefix
