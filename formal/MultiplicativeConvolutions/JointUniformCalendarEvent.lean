import MultiplicativeConvolutions.CompactCalendarBlockConcentration
import MultiplicativeConvolutions.OriginalCalendarSumTail
import MultiplicativeConvolutions.ClockObservationFiniteNet
import Mathlib.MeasureTheory.Measure.Real
import MultiplicativeConvolutions.JointCalendarRunMeasurable
import MultiplicativeConvolutions.OriginalCenterBlockAzuma

/-! Fixed-readout lower-tail concentration for actual full calendar
entropy: a finite sum of original stopped center entropies controls
the real-depth full original label. -/
noncomputable section
namespace MultiplicativeConvolutions.JointUniformCalendarEvent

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
open Topology
open MultiplicativeConvolutions.ClockObservationFiniteNet
open MultiplicativeConvolutions.OriginalCalendarSumTail
open MultiplicativeConvolutions.CompactCalendarBlockConcentration
open scoped Classical ENNReal BigOperators

variable {I J : Type*} [Fintype I] [Fintype J] {m : I→ℕ} {E : I→Set ℝ} {V : I→Type*}
  [∀ i,MeasurableSpace (V i)] [∀ i,MeasurableSingletonClass (V i)] [∀ i,Fintype (V i)]
  [∀ i,NeZero (m i)]
  (C : ∀ i,CodingData (E i) (m i)) (B : ℕ)
  (μ : ∀ i,Measure (Fin (m i))) [∀ i,IsProbabilityMeasure (μ i)] (g : ∀ i,Fin (m i)→V i)
  (e σ : ∀ i,V i→ℝ) {δ : ℝ} (hδ : 0<δ) (hE : ∀ i l,δ≤e i l)
  (s b : ∀ i,Fin (m i)→ℝ) (hD : ∀ i j,δ≤clockDuration (s i) j)
  (hMaps : ∀ i j z,((C i).S j).map z=b i j+s i j*z)
  (hde : ∀ i j,clockDuration (s i) j=e i (g i j)) (hs : ∀ i j,s i j=σ i (g i j))
  (hs₀ : ∀ i j,0 < |s i j|)




set_option maxHeartbeats 1400000 in
include hMaps hde hs hs₀ hδ hD hE in
theorem jointly_measurable_compact_calendar_block_event
    (K : Set (J→I→ℝ)) (hK : IsCompact K)
    (hBudget : ∀ P∈K,∀ j,diameterBudget P C j≤B) (r a η : ℝ) (hr : 0<r) (hη : 0≤η) :
    ∃ L : ℕ,∀ (t z : ℝ), 0≤t → ∀ (N : ℕ), (N:ℝ)*r≤t →
      z+(N:ℝ)*(blockCost J B+centerCost J B+centerCost J 1) ≤ (a-centerCost J B-η)*(N:ℝ) →
      ∃ U : Set (State I×Flat V),MeasurableSet U ∧
        ∀ c₀ : State I,validSlope c₀→(∀ i,0≤(c₀ i).1)→
          (∀ P∈K,∀ (i : ℕ) (x : Path m),a≤averageEntropy P C B μ g r (advance s hδ hD ((i:ℝ)*r) c₀ x)) →
          (calLaw μ g).real (Prod.mk c₀ ⁻¹' U)≤(L:ℝ)*Real.exp (-(η*N)^2/(2*N*(logGridSize J B r+1)^2)) ∧
          ∀ cal,(c₀,cal)∉U→∀ P∈K,z≤calEntropy P C B μ g t c₀ cal := by
  obtain ⟨F,hF⟩ := compact_readout_net C K hK r
  refine ⟨F.card,?_⟩
  intro t z ht N hDepth hTarget
  let T := (a-centerCost J B-η)*(N:ℝ)
  let f (Q : K) := centerEntropySum e σ hδ hE Q.val C B μ g r N
  let U (Q : K) : Set (State I×Flat V) := {p | f Q p≤T}
  let bad := ⋃ Q∈F,U Q
  let unsupported : Set (Flat V) := {cal | supportedCalendar μ g cal}ᶜ
  let E := bad∪Prod.snd ⁻¹' unsupported
  have hU (Q : K) : MeasurableSet (U Q) := measurableSet_le
    (centerEntropySum_measurable e σ hδ hE Q.val C B μ g r N) measurable_const
  have hBad : MeasurableSet bad := F.measurableSet_biUnion fun Q _=>hU Q
  have hUns : MeasurableSet unsupported := (measurableSet_supportedCalendar μ g).compl
  have hNull : calLaw μ g unsupported=0 := ae_iff.mp (supportedCalendar_ae μ g)
  refine ⟨E,hBad.union (measurable_snd hUns),?_⟩
  intro c₀ hc hDelay hLow
  let E₀ := Real.exp (-(η*N)^2/(2*N*(logGridSize J B r+1)^2))
  have hAz (Q : K) : (calLaw μ g).real (Prod.mk c₀ ⁻¹' U Q)≤E₀ :=
    centerEntropySum_lower_tail Q.val C B (hBudget Q.val Q.property) μ g e σ hδ hE s b hD hMaps hde hs hs₀
      r hr.le a η hη c₀ hc hDelay (hLow Q.val Q.property) N
  have hBound : (calLaw μ g).real (Prod.mk c₀ ⁻¹' bad)≤(F.card:ℝ)*E₀ := by
    have he : Prod.mk c₀ ⁻¹' bad=⋃ Q∈F,Prod.mk c₀ ⁻¹' U Q := by
      unfold bad
      simp only [preimage_iUnion]
    rw [he]
    exact (measureReal_biUnion_finset_le F _).trans
      ((Finset.sum_le_sum fun Q _=>hAz Q).trans_eq
        (by rw [Finset.sum_const,nsmul_eq_mul]))
  refine ⟨?_,?_⟩
  · have hEq : Prod.mk c₀ ⁻¹' E=(Prod.mk c₀ ⁻¹' bad)∪unsupported := by
      ext x
      simp [E]
    rw [hEq]
    have h := measureReal_union_le (μ:=calLaw μ g) (Prod.mk c₀ ⁻¹' bad) unsupported
    have hNullR : (calLaw μ g).real unsupported=0 := by simp [Measure.real,hNull]
    rw [hNullR,add_zero] at h
    exact h.trans hBound
  · intro c hcBad P hP
    have hSup : supportedCalendar μ g c := by
      by_contra hn
      exact hcBad (Or.inr hn)
    obtain ⟨Q,hQ,hNear⟩ := hF P hP
    have hGood : T<f Q (c₀,c) := by
      apply lt_of_not_ge
      intro h
      exact hcBad (Or.inl (mem_iUnion₂.mpr ⟨Q,hQ,h⟩))
    have hClose := centerEntropySum_close_of_readout e σ hδ hE P C B μ g s hD hde hs hs₀
      Q.val (hBudget P hP) (hBudget Q.val Q.property) r N (c₀,c) hc hDelay hSup hNear
    have hFull := full_entropy_ge_centerSum C B μ g e σ hδ hE s b hD hMaps hde hs hs₀ P
      (hBudget P hP) r t hr.le ht N hDepth c₀ hc hDelay c hSup
    change T<centerEntropySum e σ hδ hE Q.val C B μ g r N (c₀,c) at hGood
    change z+(N:ℝ)*(blockCost J B+centerCost J B+centerCost J 1)≤T at hTarget
    linarith only [hGood,(abs_le.mp hClose).1,hFull,hTarget]

end MultiplicativeConvolutions.JointUniformCalendarEvent
