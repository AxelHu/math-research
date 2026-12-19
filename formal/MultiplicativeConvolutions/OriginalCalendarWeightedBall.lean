import MultiplicativeConvolutions.CalendarGeometryHit
import MultiplicativeConvolutions.CalendarSurprisalCodeSum
import MultiplicativeConvolutions.CalendarBlockEntropySum
import MultiplicativeConvolutions.FiniteHitLIntegral
import MultiplicativeConvolutions.PathwiseCalendarCenterEntropy
import MultiplicativeConvolutions.AveragedOriginalClockEntropy

/-! On every supported calendar, the entropy of the full readout
dominates the sum of actual stopped center-label entropies, with
one uniform loss per block. The leftover depth need not be integral. -/
noncomputable section
namespace MultiplicativeConvolutions.OriginalCalendarWeightedBall

open Set Filter MeasureTheory ProbabilityTheory
open MultiplicativeConvolutions.IndependentCalendarPosterior
open MultiplicativeConvolutions.DependentStoppedCalendarLaw
open MultiplicativeConvolutions.DependentCalendarActualCut
open MultiplicativeConvolutions.ActualAffineCalendarCoding
open MultiplicativeConvolutions.ActualClockRescaling
open MultiplicativeConvolutions.ActualRenewalState
open MultiplicativeConvolutions.ClockMatrixObservations
open MultiplicativeConvolutions.CompactSubsystemCoding
open MultiplicativeConvolutions.OriginalClockBlockEntropy
open MultiplicativeConvolutions.CalendarBlockCenterEntropy
open MultiplicativeConvolutions.PathwiseCalendarEntropyBlock
open MultiplicativeConvolutions.PathwiseCalendarCenterEntropy
open MultiplicativeConvolutions.AveragedOriginalClockEntropy
open MultiplicativeConvolutions.FiniteHitLIntegral
open MultiplicativeConvolutions.CalendarCenterFinitePrefix
open MultiplicativeConvolutions.IndependentCalendarPosterior
open MultiplicativeConvolutions.FirstClockCut
open MultiplicativeConvolutions.FiniteGridObservationEntropy
open MultiplicativeConvolutions.CalendarGeometryHit
open MultiplicativeConvolutions.CalendarSurprisalCodeSum
open MultiplicativeConvolutions.CalendarCenterSurprisalBound
open MultiplicativeConvolutions.CalendarCenterRealizedMass
open MultiplicativeConvolutions.CalendarBlockEntropySum
open scoped Classical ENNReal BigOperators

variable {I J : Type*} [Fintype I] [Fintype J] {m : I→ℕ} {V : I→Type*} {E : I→Set ℝ}
    [∀ i,MeasurableSpace (V i)] [∀ i,MeasurableSingletonClass (V i)] [∀ i,Fintype (V i)]
    (P : J→I→ℝ) (C : ∀ i,CodingData (E i) (m i)) (B : ℕ) (hB : ∀ j,diameterBudget P C j≤B)
    (μ : ∀ i,Measure (Fin (m i))) [∀ i,IsProbabilityMeasure (μ i)] (g : ∀ i,Fin (m i)→V i)
    (e σ : ∀ i,V i→ℝ) {δ : ℝ} (hδ : 0<δ) (hE : ∀ i l,δ≤e i l)


variable [∀ i,NeZero (m i)]
    (s b : ∀ i,Fin (m i)→ℝ) (hMaps : ∀ i j z,((C i).S j).map z=b i j+s i j*z)
    (hde : ∀ i j,clockDuration (s i) j=e i (g i j)) (hs : ∀ i j,s i j=σ i (g i j))
    (hs₀ : ∀ i j,0 < |s i j|) (hD : ∀ i j,δ≤clockDuration (s i) j)


def ballListSize (J : Type*) [Fintype J] (B : ℕ) : ℕ := (2*(B+2)+1)^(Fintype.card J)

def weightedCalendarHit (r d : ℝ) (N : ℕ) (q : State I×Flat V) (y : J→ℝ) (x : Letters m) : ℝ≥0∞ :=
  if coordinateHit d y (obs P C q.1 x) then
    ENNReal.ofReal (Real.exp (calendarSurprisalSum P C B μ g e hδ hE σ r N (q,x))) else 0

theorem measurable_weightedCalendarHit (r d : ℝ) (N : ℕ) (q : State I×Flat V) (y : J→ℝ) :
    Measurable (weightedCalendarHit P C B μ g e σ hδ hE r d N q y) := by
  have hf : Measurable (obs P C q.1) :=
    (measurable_obs P C).comp (measurable_const.prodMk measurable_id)
  have hS : Measurable (fun x=>calendarSurprisalSum P C B μ g e hδ hE σ r N (q,x)) :=
    (measurable_calendarSurprisalSum P C B μ g e hδ hE σ r N).comp (measurable_const.prodMk measurable_id)
  exact Measurable.ite (measurableSet_coordinateHit_preimage _ hf d y)
    (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp hS)) measurable_const

theorem centerSurprisal_exp_le_prefix_inv (r : ℝ) (q : State I×Flat V) (x : Letters m) :
    let k := calCut e hδ hE r (fun i=>(q.1 i).1) q.2
    let F := centerLabel P C B r q.1 k
    ENNReal.ofReal (Real.exp (centerSurprisal P C B μ g e hδ hE r q.1 q.2 x))≤
      ((prefixPosterior μ g k q.2) (F ⁻¹' {F (pre k x)}))⁻¹ := by
  intro k F
  let w := (prefixPosterior μ g k q.2) (F ⁻¹' {F (pre k x)})
  let W := prefixPosterior μ g k q.2
  haveI : IsProbabilityMeasure W := by unfold W prefixPosterior; infer_instance
  have hFin : w≠⊤ := measure_ne_top W _
  unfold centerSurprisal
  rw [centerCalendarMass_eq_prefix P C B μ g e hδ hE r q.1 q.2 _]
  change ENNReal.ofReal (Real.exp (-Real.log w.toReal))≤ w⁻¹
  by_cases hw : w=0
  · simp [hw]
  · have hp := ENNReal.toReal_pos hw hFin
    rw [Real.exp_neg,Real.exp_log hp,ENNReal.ofReal_inv_of_pos hp,ENNReal.ofReal_toReal hFin]

set_option maxHeartbeats 1800000 in
include hB hMaps hde hs hs₀ hD in
theorem weightedCalendarHit_bound (r : ℝ) (hr : 0≤r) (N : ℕ) :
    ∀ (q : State I×Flat V) (d : ℝ) (y : J→ℝ), (N:ℝ)*r≤d →
      validSlope q.1 → supportedCalendar μ g q.2 →
      (∫⁻ x,weightedCalendarHit P C B μ g e σ hδ hE r d N q y x
        ∂productPosterior (fun p : I×ℕ=>μ p.1) (fun p=>g p.1) q.2)≤
        ((ballListSize J B:ℕ):ℝ≥0∞)^N := by
  let κ : Kernel (Flat V) (Letters m) := productPosterior (fun p : I×ℕ=>μ p.1) (fun p=>g p.1)
  let L : ℝ≥0∞ := (ballListSize J B:ℕ)
  induction N with
  | zero =>
    intro q d y _ _ _
    have h₀ (x : Letters m) : weightedCalendarHit P C B μ g e σ hδ hE r d 0 q y x≤1 := by
      unfold weightedCalendarHit calendarSurprisalSum
      split <;> simp
    simpa only [pow_zero,lintegral_const,measure_univ,mul_one] using (lintegral_mono (μ:=κ q.2) h₀)
  | succ N ih =>
    intro q d y hd hS hC
    let q₁ := calendarStep e σ hδ hE r q
    let k := calCut e hδ hE r (fun i=>(q.1 i).1) q.2
    let W := prefixPosterior μ g k q.2
    let S := κ q₁.2
    haveI : IsProbabilityMeasure W := by unfold W prefixPosterior; infer_instance
    let f := centerLabel P C B r q.1 k
    let z (w : Prefix k (fun i=>Fin (m i))) := matrixRead P (centerFromWord C q.1 w)
    let Y (w : Prefix k (fun i=>Fin (m i))) (j : J) := Real.exp r*(y j-z w j)
    let A := allowedGridWords (radius B r) B (Real.exp r) y
    let H (p : Prefix k (fun i=>Fin (m i))×Letters m) :=
      weightedCalendarHit P C B μ g e σ hδ hE r (d-r) N q₁ (Y p.1) p.2
    have hH₀ (w : Prefix k (fun i=>Fin (m i))) : Measurable (fun x=>H (w,x)) :=
      measurable_weightedCalendarHit P C B μ g e σ hδ hE r (d-r) N q₁ (Y w)
    have hH : Measurable H := measurable_of_countable_index measurable_fst
      (fun w (p : Prefix k (fun i=>Fin (m i))×Letters m)=>H (w,p.2))
      (fun w=>(hH₀ w).comp measurable_snd)
    have hF : Measurable f := measurable_of_countable _
    have hNext := supported_calendarStep_valid μ g e σ hδ hE s hde hs hs₀ hD r q hS hC
    have hd' : (N:ℝ)*r≤d-r := by
      rw [Nat.cast_succ,add_mul,one_mul] at hd
      linarith only [hd]
    have hTail (w : Prefix k (fun i=>Fin (m i))) : (∫⁻ x,H (w,x) ∂S)≤L^N :=
      ih q₁ (d-r) (Y w) hd' hNext.1 hNext.2.2
    have hProd : (∫⁻ p,inverseHitWeight W f A p.1*H p ∂W.prod S)≤((A.card:ℝ≥0∞))*L^N :=
      inverseHitWeight_product_step W f hF S A H hH (L^N) hTail
    have hAC : (A.card:ℝ≥0∞)≤L := by
      change ((allowedGridWords (radius B r) B (Real.exp r) y).card:ℝ≥0∞)≤(ballListSize J B:ℕ)
      exact_mod_cast allowedGridWords_card (radius B r) B (Real.exp r) y
    have hSplit : (κ q.2).map (fun x : Letters m=>(pre k x,rest k x))=W.prod S :=
      dependent_stopped_posterior_split μ g (calCut e hδ hE r (fun i=>(q.1 i).1)) q.2
    have hMapM : Measurable (fun x : Letters m=>(pre k x,rest k x)) :=
      (measurable_pre k).prodMk (measurable_rest k)
    have hIntegrand : Measurable (fun p=>inverseHitWeight W f A p.1*H p) :=
      ((measurable_inverseHitWeight W f hF A).comp measurable_fst).mul hH
    have hSlope (i : I) : |(q₁.1 i).2|≤1 := by
      rw [hNext.1 i,←Real.exp_zero,Real.exp_le_exp]
      exact neg_nonpos.mpr (hNext.2.1 i)
    have hObs := supported_calendar_observation_split P C μ g e σ hδ hE s b hMaps hde hs hD r q.1 q.2 hC
    have hScale : r≤d := by
      have h := mul_nonneg (Nat.cast_nonneg N : 0≤(N:ℝ)) hr
      linarith only [h,hd']
    have hDom : ∀ᵐ x ∂κ q.2,weightedCalendarHit P C B μ g e σ hδ hE r d (N+1) q y x≤
        inverseHitWeight W f A (pre k x)*H (pre k x,rest k x) := by
      filter_upwards [hObs] with x hx
      by_cases hit : coordinateHit d y (obs P C q.1 x)
      · have hPoint : obs P C q.1 x=(fun j=>z (pre k x) j+Real.exp (-r)*obs P C q₁.1 (rest k x) j) :=
          funext hx
        have hBefore := hit
        rw [hPoint] at hit
        have hGood := (coordinateHit_rescale r d (z (pre k x)) (obs P C q₁.1 (rest k x)) y).mp hit
        have hAllowed : f (pre k x)∈A :=
          allowedGridWords_of_actual_hit B r d hScale _ _ _
            (fun j=>(readout_bound P C q₁.1 hSlope (rest k x) j).trans (hB j)) hit
        unfold H
        rw [weightedCalendarHit,if_pos hBefore,weightedCalendarHit,if_pos hGood,calendarSurprisalSum,
          Real.exp_add,ENNReal.ofReal_mul (Real.exp_pos _).le]
        change ENNReal.ofReal (Real.exp (centerSurprisal P C B μ g e hδ hE r q.1 q.2 x))*
          ENNReal.ofReal (Real.exp (calendarSurprisalSum P C B μ g e hδ hE σ r N (q₁,rest k x)))≤ _
        have hWeight := centerSurprisal_exp_le_prefix_inv P C B μ g e hδ hE r q x
        unfold inverseHitWeight
        rw [if_pos hAllowed]
        exact mul_le_mul_left hWeight _
      · simp only [weightedCalendarHit,if_neg hit,zero_le]
    have hMove : (∫⁻ x,inverseHitWeight W f A (pre k x)*H (pre k x,rest k x) ∂κ q.2)≤
        (A.card:ℝ≥0∞)*L^N := by
      rw [←lintegral_map hIntegrand hMapM,hSplit]
      exact hProd
    change (∫⁻ x,weightedCalendarHit P C B μ g e σ hδ hE r d (N+1) q y x ∂κ q.2)≤L^(N+1)
    rw [pow_succ']
    exact (lintegral_mono_ae hDom).trans (hMove.trans (mul_le_mul_left hAC _))

end MultiplicativeConvolutions.OriginalCalendarWeightedBall
