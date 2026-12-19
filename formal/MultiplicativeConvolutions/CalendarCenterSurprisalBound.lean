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
namespace MultiplicativeConvolutions.CalendarCenterSurprisalBound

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
open scoped Classical ENNReal BigOperators

variable {I J : Type*} [Fintype I] [Fintype J] {m : I→ℕ} {E : I→Set ℝ} {V : I→Type*}
  [∀ i,MeasurableSpace (V i)] [∀ i,MeasurableSingletonClass (V i)] [∀ i,Fintype (V i)]
  [∀ i,NeZero (m i)]
  (P : J→I→ℝ) (C : ∀ i,CodingData (E i) (m i)) (B : ℕ)
  (μ : ∀ i,Measure (Fin (m i))) [∀ i,IsProbabilityMeasure (μ i)] (g : ∀ i,Fin (m i)→V i)
  (e : ∀ i,V i→ℝ) {δ : ℝ} (hδ : 0<δ) (hE : ∀ i l,δ≤e i l)



set_option maxHeartbeats 1000000 in
theorem centerCalendarMass_eq_prefix (t : ℝ) (c₀ : State I) (cal : Flat V)
    (a : GridWord J (radius B t)) :
    let k := calCut e hδ hE t (fun i=>(c₀ i).1) cal
    centerCalendarMass P C B μ g e hδ hE t c₀ cal a=
      obsWeight (prefixPosterior μ g k cal) (centerLabel P C B t c₀ k) a := by
  intro k
  let Q := productPosterior (fun p : I×ℕ=>μ p.1) (fun p=>g p.1) cal
  let R := productPosterior (fun p : I×ℕ=>μ p.1) (fun p=>g p.1) (rest k cal)
  let U := prefixPosterior μ g k cal
  let w := pre (X:=fun i=>Fin (m i)) k
  have hSplit : Q.map (fun x=>(w x,rest k x))=U.prod R :=
    dependent_stopped_posterior_split μ g (calCut e hδ hE t (fun i=>(c₀ i).1)) cal
  have hm : Q.map w=U := by
    have hEq : Prod.fst ∘ (fun x=>(w x,rest k x))=w := rfl
    rw [←hEq,←Measure.map_map measurable_fst ((measurable_pre k).prodMk (measurable_rest k)),hSplit,
      Measure.map_fst_prod,measure_univ,one_smul]
  let L := centerLabel P C B t c₀ k
  have hL : Measurable L := measurable_of_countable _
  change obsWeight Q (L ∘ w) a=obsWeight U L a
  unfold obsWeight
  rw [←hm,Measure.map_apply (measurable_pre k) (hL (measurableSet_singleton a))]
  rfl

omit [Fintype J] in
theorem centerSurprisal_nonneg (t : ℝ) (c₀ : State I) (cal : Flat V) (x : Letters m) :
    0≤centerSurprisal P C B μ g e hδ hE t c₀ cal x := by
  unfold centerSurprisal centerCalendarMass obsWeight
  apply neg_nonneg.mpr
  apply Real.log_nonpos ENNReal.toReal_nonneg
  let κ := productPosterior (fun p : I×ℕ=>μ p.1) (fun p=>g p.1) cal
  let f := centerCalendarLabel P C B e hδ hE t c₀ cal
  let U := f ⁻¹' {f x}
  change (κ U).toReal≤1
  have hU : κ U≤1 := (measure_mono (Set.subset_univ U)).trans_eq (measure_univ (μ:=κ))
  simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top hU

set_option maxHeartbeats 1300000 in
theorem centerSurprisal_le_word_budget (t : ℝ) (c₀ : State I) (cal : Flat V) (x : Letters m)
    (hDelay : ∀ i,0≤(c₀ i).1) (hCal : ∀ p,g p.1 (x p)=cal p)
    (q : ℝ) (hq : 0<q) (hq₁ : q≤1) (hAtom : ∀ i j,ENNReal.ofReal q≤μ i {j}) :
    centerSurprisal P C B μ g e hδ hE t c₀ cal x≤
      -(Fintype.card I*cutCap δ t:ℕ)*Real.log q := by
  let k := calCut e hδ hE t (fun i=>(c₀ i).1) cal
  let w := pre (X:=fun i=>Fin (m i)) k x
  let f := centerLabel P C B t c₀ k
  let κ := prefixPosterior μ g k cal
  let K := Fintype.card I*cutCap δ t
  have hN : (∑ i,k i)≤K := by
    unfold K
    exact (Finset.sum_le_sum (fun i _=>calCut_le_cap e hδ hE t c₀ cal hDelay i)).trans_eq
      (by simp)
  have hWord : (ENNReal.ofReal q)^(∑ i,k i)≤κ {w} :=
    prefixPosterior_ge_word μ g k cal w (fun p=>hCal (p.1,p.2.val)) (ENNReal.ofReal q) hAtom
  have hOne : ENNReal.ofReal q≤1 := by
    rw [←ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hq₁
  have hW : (ENNReal.ofReal q)^K≤κ (f ⁻¹' {f w}) := by
    refine (pow_le_pow_right_of_le_one' hOne hN).trans (hWord.trans (measure_mono ?_))
    intro z hz
    have hz' : z=w := hz
    simp only [hz',mem_preimage,mem_singleton_iff]
  haveI : IsProbabilityMeasure κ := by
    unfold κ prefixPosterior
    infer_instance
  have hReal := ENNReal.toReal_mono (measure_ne_top κ _) hW
  rw [ENNReal.toReal_pow,ENNReal.toReal_ofReal hq.le] at hReal
  have hLog := Real.log_le_log (pow_pos hq K) hReal
  change -Real.log (centerCalendarMass P C B μ g e hδ hE t c₀ cal (f w))≤-(K:ℝ)*Real.log q
  rw [centerCalendarMass_eq_prefix P C B μ g e hδ hE t c₀ cal (f w)]
  change -Real.log ((κ (f ⁻¹' {f w})).toReal)≤-(K:ℝ)*Real.log q
  rw [Real.log_pow] at hLog
  linarith only [hLog]

end MultiplicativeConvolutions.CalendarCenterSurprisalBound
