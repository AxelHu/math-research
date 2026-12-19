import MultiplicativeConvolutions.OriginalCalendarWeightedBall
import MultiplicativeConvolutions.OriginalCalendarRemovedMass
import MultiplicativeConvolutions.ExponentialHitRestriction
import MultiplicativeConvolutions.BlockMarginChoice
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
namespace MultiplicativeConvolutions.OriginalCalendarSmallBall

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
open MultiplicativeConvolutions.OriginalCalendarWeightedBall
open MultiplicativeConvolutions.OriginalCalendarRemovedMass
open MultiplicativeConvolutions.ExponentialHitRestriction
open MultiplicativeConvolutions.OriginalStoppedConditionalMean
open MultiplicativeConvolutions.OriginalCenterSurprisalMean
open MultiplicativeConvolutions.BlockTailScaling
open MultiplicativeConvolutions.BlockMarginChoice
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



include hB hMaps hde hs hs₀ hD in
theorem goodCalendarCodes_small_ball (r d : ℝ) (hr : 0≤r) (N : ℕ) (hDepth : (N:ℝ)*r≤d)
    (u : ℝ) (c₀ : State I) (hc : validSlope c₀) (cal : Flat V) (y : J→ℝ) :
    let G := goodCalendarCodes P C B μ g e hδ hE σ r N (u+(N:ℝ)*Real.log (ballListSize J B)) c₀
    (productPosterior (fun p : I×ℕ=>μ p.1) (fun p=>g p.1) cal).restrict {x | (cal,x)∈G}
      {x | coordinateHit d y (obs P C c₀ x)}≤ENNReal.ofReal (Real.exp (-u)) := by
  intro G
  let K := productPosterior (fun p : I×ℕ=>μ p.1) (fun p=>g p.1)
  let A := {x : Letters m|coordinateHit d y (obs P C c₀ x)}
  have hA : MeasurableSet A := measurableSet_coordinateHit_preimage (obs P C c₀)
    ((measurable_obs P C).comp (measurable_const.prodMk measurable_id)) d y
  have hG : MeasurableSet G := measurableSet_goodCalendarCodes P C B μ g e hδ hE σ r N _ c₀
  change (K cal).restrict {x | (cal,x)∈G} A≤_
  rw [Measure.restrict_apply hA]
  by_cases hCal : supportedCalendar μ g cal
  · let f (x : Letters m) := calendarSurprisalSum P C B μ g e hδ hE σ r N ((c₀,cal),x)
    have hf : Measurable f :=
      (measurable_calendarSurprisalSum P C B μ g e hδ hE σ r N).comp (measurable_const.prodMk measurable_id)
    have hEq : {x : Letters m | (cal,x)∈G}={x | u+(N:ℝ)*Real.log (ballListSize J B)≤f x} := by
      ext x
      change (supportedCalendar μ g cal ∧ _) ↔ _
      exact and_iff_right hCal
    have hList : 0<ballListSize J B := by unfold ballListSize; positivity
    have hMom := weightedCalendarHit_bound P C B hB μ g e σ hδ hE s b hMaps hde hs hs₀ hD r hr N (c₀,cal) d y
      hDepth hc hCal
    rw [hEq]
    exact exp_hit_restriction (K cal) f A hf hA (ballListSize J B) N hList u hMom
  · have hEq : {x : Letters m | (cal,x)∈G}=∅ := by
      ext x
      change (supportedCalendar μ g cal ∧ _) ↔ False
      simp [hCal]
    rw [hEq,inter_empty,measure_empty]
    exact zero_le _

set_option maxHeartbeats 1600000 in
include hMaps hde hs hs₀ hδ hD hE in
theorem original_small_ball_uniform_family_of_drift
    (K : Set (J→I→ℝ)) (hBudget : ∀ P∈K,∀ j,diameterBudget P C j≤B)
    (p₀ : ℝ) (hp₀ : 0<p₀) (hp₀₁ : p₀≤1) (hAtom : ∀ i j,ENNReal.ofReal p₀≤μ i {j})
    (u v D M : ℝ) (hu : 0≤u) (huv : u<v) (hvD : v<D) (hM : 0≤M)
    (S : Set (State I)) (hState : ∀ c₀∈S,validSlope c₀ ∧ ∀ i,0≤(c₀ i).1)
    (hLow : ∀ P∈K,∀ c₀∈S,∀ (r : ℝ),0≤r→∀ (i : ℕ) (x : Path m),
      D*r-M≤averageEntropy P C B μ g r (advance s hδ hD ((i:ℝ)*r) c₀ x)) :
    ∃ A c : ℝ,0<A ∧ 0<c ∧ ∀ P∈K,∀ (d : ℝ),0≤d→∀ c₀∈S,
      ∃ G : Set (Flat V×Letters m),MeasurableSet G ∧
        (∫⁻ cal,productPosterior (fun p : I×ℕ=>μ p.1) (fun p=>g p.1) cal
          {x | (cal,x)∉G} ∂calLaw μ g).toReal≤A*Real.exp (-c*d) ∧
        ∀ cal y,(productPosterior (fun p : I×ℕ=>μ p.1) (fun p=>g p.1) cal).restrict
          {x | (cal,x)∈G} {x | coordinateHit d y (obs P C c₀ x)}≤ENNReal.ofReal (Real.exp (-(u*d))) := by
  let L := M+centerCost J B+Real.log (ballListSize J B)
  have hC : 0≤centerCost J B := Real.log_natCast_nonneg _
  have hL : 0≤L := by unfold L; exact add_nonneg (add_nonneg hM hC) (Real.log_natCast_nonneg _)
  obtain ⟨r,η,t₀,hr,hη,ht₀,hChoose⟩ := choose_block_margin u v D L hu huv hvD hL
  let a := D*r-M
  let W := blockWordLoss (I:=I) (δ:=δ) p₀ r+1
  have hW : 0<W := by
    have h := blockWordLoss_nonneg (I:=I) (δ:=δ) p₀ r hp₀ hp₀₁
    unfold W
    linarith only [h]
  let c := η^2/(4*r*W^2)
  have hc : 0<c := by unfold c; positivity
  let A := Real.exp (c*t₀)
  have hA : 0<A := Real.exp_pos _
  have hA₁ : 1≤A := by
    unfold A
    rw [←Real.exp_zero]
    have h : 0≤t₀ := (mul_nonneg (show 0≤(2:ℝ) by norm_num) hr.le).trans ht₀
    exact Real.exp_le_exp.mpr (mul_nonneg hc.le h)
  refine ⟨A,c,hA,hc,?_⟩
  intro P hP d hd c₀ hc₀
  have hB := hBudget P hP
  by_cases h : t₀≤d
  · let N := ⌊d/r⌋₊
    let T := u*d+(N:ℝ)*Real.log (ballListSize J B)
    have hN := hChoose d h
    have hTarget : T≤(a-centerCost J B-η)*(N:ℝ) := by
      have H : u*d+(N:ℝ)*L≤(r*D-η)*(N:ℝ) := hN.2.2
      dsimp only [L,a,T] at H ⊢
      nlinarith only [H]
    let G := goodCalendarCodes P C B μ g e hδ hE σ r N T c₀
    refine ⟨G,measurableSet_goodCalendarCodes P C B μ g e hδ hE σ r N T c₀,?_,?_⟩
    · have hLoss := removedCalendarCodes_azuma P C B μ g e hδ hE s hD hde σ hs hB b hMaps hs₀ p₀ r hr.le
        a η hη.le hp₀ hp₀₁ hAtom c₀ (hState c₀ hc₀).1 (hState c₀ hc₀).2
        (fun i x=>hLow P hP c₀ hc₀ r hr.le i x) N T hTarget
      have hExp := exponential_from_blocks r d η W hr hη hW (ht₀.trans h)
      exact hLoss.trans (hExp.trans (le_mul_of_one_le_left (Real.exp_pos _).le hA₁))
    · exact fun cal y=>goodCalendarCodes_small_ball P C B hB μ g e σ hδ hE s b hMaps hde hs hs₀ hD
        r d hr.le N hN.2.1 (u*d) c₀ (hState c₀ hc₀).1 cal y
  · refine ⟨∅,MeasurableSet.empty,?_,?_⟩
    · have h₀ : 0≤c*t₀+-c*d := by nlinarith only [mul_nonneg hc.le (sub_nonneg.mpr (lt_of_not_ge h).le)]
      have hh : 1≤A*Real.exp (-c*d) := by
        unfold A
        rw [←Real.exp_add,←Real.exp_zero]
        exact Real.exp_le_exp.mpr h₀
      simpa only [mem_empty_iff_false,not_false_eq_true,setOf_true,measure_univ,lintegral_const,
        one_mul,ENNReal.toReal_one] using hh
    · intro cal y
      rw [show {x : Letters m | (cal,x) ∈ (∅ : Set (Flat V×Letters m))}=∅ by simp,Measure.restrict_empty]
      simp

end MultiplicativeConvolutions.OriginalCalendarSmallBall
