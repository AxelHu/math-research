import MultiplicativeConvolutions.OriginalCenterReadingAdapted
import MultiplicativeConvolutions.CalendarRunOriginalPath
import MultiplicativeConvolutions.PredictableCalendarDrift

/-! The actual entropy readings along a single original clock path
satisfy the bounded predictable Azuma estimate. The filtration uses
the actual number of letters read on each arm at each deterministic
block time, and the next-block mean uses the actual fresh calendar. -/
noncomputable section
namespace MultiplicativeConvolutions.OriginalCenterBlockAzuma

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
open MultiplicativeConvolutions.OriginalCalendarCenterDrift
open MultiplicativeConvolutions.OriginalCenterReadingAdapted
open MultiplicativeConvolutions.CalendarRunOriginalPath
open MultiplicativeConvolutions.PredictableCalendarDrift
open scoped Classical ENNReal NNReal BigOperators ProbabilityTheory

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

attribute [local irreducible] centerCalEntropy
set_option maxHeartbeats 1800000 in
include hB hMaps hde hs hs₀ in
theorem center_readings_azuma (r : ℝ) (hr : 0≤r) (a η : ℝ) (hη : 0≤η)
    (c₀ : State I) (hc : validSlope c₀) (hDelay : ∀ i,0≤(c₀ i).1)
    (hLow : ∀ (i : ℕ) (x : Path m),
      a≤averageEntropy P C B μ g r (advance s hδ hD ((i:ℝ)*r) c₀ x)) (N : ℕ) :
    (pathLaw μ).real {x | (∑ i∈Finset.range N,
      centerBlockReading P C B μ g e hδ hE s hD ((i:ℝ)*r) r c₀ x)≤(a-centerCost J B-η)*N}≤
      Real.exp (-(η*N)^2/(2*N*(logGridSize J B r+1)^2)) := by
  let Q := pathLaw μ
  let time (i : ℕ) := ((i:ℝ)+1)*r
  have hTime : Monotone time := by
    intro i j hij
    exact (mul_le_mul_of_nonneg_right (add_le_add (by exact_mod_cast hij) le_rfl) hr)
  let ℱ := stoppedFiltration s hδ hD c₀ time hTime
  let Z (i : ℕ) := centerBlockReading P C B μ g e hδ hE s hD ((i:ℝ)*r) r c₀
  let M := logGridSize J B r
  let M' : ℝ≥0 := Real.toNNReal (M+1)
  have hM₀ : 0≤M := by unfold M logGridSize; exact Real.log_natCast_nonneg _
  have hM' : (M':ℝ)=M+1 := Real.coe_toNNReal _ (by linarith only [hM₀])
  have hAd : StronglyAdapted ℱ Z := by
    intro i
    have hm := centerBlockReading_adapted P C B μ g e hδ hE s hD hde ((i:ℝ)*r) r hr c₀
    have ht : ((i:ℝ)*r)+r=time i := by unfold time; ring
    rw [ht] at hm
    exact hm.stronglyMeasurable
  have hBand (i : ℕ) : ∀ᵐ x ∂Q,Z i x∈Icc (0:ℝ) M' := by
    apply Eventually.of_forall
    intro x
    have h := centerBlockReading_band P C B μ g e hδ hE s hD ((i:ℝ)*r) r c₀ x
    rw [mem_Icc,hM']
    exact ⟨h.1,h.2.trans (by linarith only)⟩
  have h0 : a-centerCost J B≤∫ x,Z 0 x ∂Q := by
    have hx : ∃ x : Path m,True := ⟨fun _ _=>0,trivial⟩
    obtain ⟨x,_⟩ := hx
    have h₀ : a≤averageEntropy P C B μ g r c₀ := by
      simpa only [Nat.cast_zero,zero_mul,advance_zero s hδ hD c₀ hDelay x] using hLow 0 x
    have hMean : averageEntropy P C B μ g r c₀-centerCost J B≤
        ∫ c,centerCalEntropy P C B μ g e hδ hE r c₀ c ∂calLaw μ g :=
      mean_center_lower P C B μ g e hδ hE hB b s hMaps σ hde hs hs₀ hD r c₀ hc hDelay
    have hI : (∫ x,Z 0 x ∂Q)= ∫ c,centerCalEntropy P C B μ g e hδ hE r c₀ c ∂calLaw μ g := by
      let F : Flat V→ℝ := fun c=>centerCalEntropy P C B μ g e hδ hE r c₀ c
      have hObs : Measurable (fun q : State I×Flat V=>centerCalEntropy P C B μ g e hδ hE r q.1 q.2) :=
        measurable_centerCalEntropy P C B μ g e hδ hE r
      have hPair : Measurable (fun c : Flat V=>(c₀,c)) := measurable_const.prodMk measurable_id
      have hF : Measurable F := hObs.comp hPair
      have hMap : Q.map (calendarPath g)=calLaw μ g := calendarPath_map_eq_prior μ g
      have hEq : Z 0=F ∘ calendarPath g := by
        funext x
        simp only [Z,F,Nat.cast_zero,zero_mul,centerBlockReading,Function.comp_apply,
          advance_zero s hδ hD c₀ hDelay x,unused_zero s hδ hD c₀ hDelay x]
      rw [hEq,←hMap]
      exact (integral_map (measurable_calendarPath g).aemeasurable hF.aestronglyMeasurable).symm
    rw [hI]
    exact (sub_le_sub_right h₀ (centerCost J B)).trans hMean
  have hCond (i : ℕ) : ∀ᵐ x ∂Q,a-centerCost J B≤(Q[Z (i+1)|ℱ i]) x := by
    have h := centerBlockReading_conditional_lower P C B μ g e hδ hE s hD hB b hMaps σ hde hs hs₀
      (((i+1:ℕ):ℝ)*r) r a c₀ hc (hLow (i+1))
    have ht : (((i+1:ℕ):ℝ)*r)=time i := by simp [time]
    simpa only [Z,ℱ,stoppedFiltration,←ht] using h
  have H := bounded_predictable_drift_lower_tail (μ:=Q) (ℱ:=ℱ) (Z:=Z) hAd hBand hη h0 hCond N
  rw [hM'] at H
  exact H

end MultiplicativeConvolutions.OriginalCenterBlockAzuma
