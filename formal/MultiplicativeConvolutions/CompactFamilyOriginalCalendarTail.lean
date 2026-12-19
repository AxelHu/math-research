import MultiplicativeConvolutions.CompactCalendarExponentialTail
import MultiplicativeConvolutions.CompactFamilyOriginalEntropyLower
import Mathlib.Topology.Semicontinuity.Basic
/-! The actual clock lower entropy estimate is uniform over compact
families of observations. Around each observation the SAME continuous
minorant works, so its original-clock Cesaro time is uniform there.
A finite subcover makes the offset error uniform over the whole family. -/
noncomputable section
namespace MultiplicativeConvolutions.CompactFamilyOriginalCalendarTail

open Filter MeasureTheory Set Topology ProbabilityTheory
open MultiplicativeConvolutions.ActualClockRescaling
open MultiplicativeConvolutions.ActualFreshCalendarAverage
open MultiplicativeConvolutions.DependentStoppedCalendarLaw
open MultiplicativeConvolutions.BernoulliPrefixLaw
open MultiplicativeConvolutions.CompactSubsystemCoding
open MultiplicativeConvolutions.SignedClockGroup
open MultiplicativeConvolutions.ClockHaarDensity
open MultiplicativeConvolutions.ClockMatrixObservations
open MultiplicativeConvolutions.CompactClockStateSpace
open MultiplicativeConvolutions.InvariantCompactClockState
open MultiplicativeConvolutions.CompactClockHarmonic
open MultiplicativeConvolutions.AveragedClockCoupling
open MultiplicativeConvolutions.JointClockMeasurability
open MultiplicativeConvolutions.ActualRenewalState
open MultiplicativeConvolutions.OriginalClockBlockEntropy
open MultiplicativeConvolutions.HaarStationaryEntropyRate
open MultiplicativeConvolutions.AveragedOriginalClockEntropy
open MultiplicativeConvolutions.ParametricShiftedClockEntropy
open MultiplicativeConvolutions.ShiftSmoothedStationaryEntropy
open MultiplicativeConvolutions.ShiftedMeanBound
open MultiplicativeConvolutions.OriginalEntropyUniformLower
open MultiplicativeConvolutions.EntropyContinuousMinorants
open MultiplicativeConvolutions.UniformLowerCompactFamily
open MultiplicativeConvolutions.CompactFamilyOriginalEntropyLower
open MultiplicativeConvolutions.CompactCalendarExponentialTail
open scoped Classical ENNReal BigOperators BoundedContinuousFunction

variable {I J : Type*} [Fintype I] [Fintype J] {m : I→ℕ} {E : I→Set ℝ}
    {V : I→Type*} [∀ i,MeasurableSpace (V i)] [∀ i,MeasurableSingletonClass (V i)] [∀ i,Fintype (V i)]
    [∀ i,NeZero (m i)] (C : ∀ i,CodingData (E i) (m i)) (B : ℕ)
    (μ : ∀ i,Measure (Fin (m i))) [∀ i,IsProbabilityMeasure (μ i)]
    (g : ∀ i,Fin (m i)→V i) (s : ∀ i,Fin (m i)→ℝ) (hs₀ : ∀ i j,0 < |s i j|)
    (e σ : ∀ i,V i→ℝ) (hde : ∀ i j,clockDuration (s i) j=e i (g i j))
    (hs : ∀ i j,s i j=σ i (g i j)) {δ : ℝ} (hδ : 0<δ)
    (hD : ∀ i j,δ≤clockDuration (s i) j) (hE : ∀ i l,δ≤e i l)
    (b : ∀ i,Fin (m i)→ℝ) (hMaps : ∀ i j z,((C i).S j).map z=b i j+s i j*z)
    (maxLetter : ∀ i,Fin (m i)) (hMax : ∀ i j,clockDuration (s i) j≤clockDuration (s i) (maxLetter i))
    (p : ∀ i,Fin (m i)→ℝ) (hp : ∀ i j,0<p i j) (hp1 : ∀ i,∑ j,p i j=1)
    (hμ : ∀ i j,μ i {j}=ENNReal.ofReal (p i j)) (H : Measure (clockGroup s)) [H.IsAddHaarMeasure]
    {W : ℝ} (hW : ∀ i j,clockDuration (s i) j≤W)


omit [∀ i,NeZero (m i)] in
include hs₀ hMax in
theorem uniform_state_after_clock
    (D M : ℝ) (K : Set (Budget (J:=J) C B))
    (hRate : ∀ P∈K,∀ v : admissible s maxLetter,∀ r : ℝ,0≤r→D*r-M≤entropyAt P.val C B μ g s r v.val)
    (P : Budget (J:=J) C B) (hP : P∈K) (v : admissible s maxLetter)
    (r t : ℝ) (hr : 0≤r) (ht : 0≤t) (x : Path m) :
    D*r-M≤averageEntropy P.val C B μ g r (advance s hδ hD t (embedState v.val.val) x) := by
  let v' : admissible s maxLetter :=
    ⟨groupAdvance s hδ hD t v.val x,groupAdvance_preserves_stateSpace s hs₀ hδ hD
      (fun i=>clockDuration (s i) (maxLetter i)) hMax v.val v.property x ht⟩
  have H := hRate P hP v' r hr
  change D*r-M≤averageEntropy P.val C B μ g r (embedState (groupAdvance s hδ hD t v.val x).val) at H
  rwa [embed_groupAdvance s hs₀ hδ hD] at H

set_option maxHeartbeats 1700000 in
include hs₀ hδ hD hMax hde hs hE hMaps hp hp1 hμ hW in
theorem original_calendar_concentration_uniform
    (D : Budget (J:=J) C B→ℝ) (hDlc : LowerSemicontinuous D)
    (hLimit : ∀ P,Tendsto (fun n : ℕ=>steadyEntropy P.val C B μ g s p H n/(n:ℝ)) atTop (𝓝 (D P)))
    (K : Set (Budget (J:=J) C B)) (hK : IsCompact K) (u : ℝ) (hu : 0≤u) (hD₀ : ∀ P∈K,u<D P) :
    ∃ A c : ℝ,0<A ∧ 0<c ∧ ∀ (t : ℝ),0≤t→∀ v : admissible s maxLetter,
      ∃ U : Set (Flat V),MeasurableSet U ∧ (calLaw μ g).real U≤A*Real.exp (-c*t) ∧
        ∀ cal∉U,∀ P∈K,u*t≤calEntropy P.val C B μ g t (embedState v.val.val) cal := by
  classical
  by_cases hN : K.Nonempty
  · obtain ⟨P₀,hP₀,hMin⟩ := (hDlc.lowerSemicontinuousOn K).exists_isMinOn hN hK
    obtain ⟨D₀,huD,hDmin⟩ := exists_between (hD₀ P₀ hP₀)
    obtain ⟨v₀,huv,hvD⟩ := exists_between huD
    obtain ⟨M,hM,hRate⟩ := uniform_rate_original_compact C B μ g s hs₀ e σ hde hs hδ hD hE
      b hMaps maxLetter hMax p hp hp1 hμ H hW D hLimit K hK D₀ (hu.trans huD.le)
      (fun P hP=>hDmin.trans_le (hMin hP))
    let K' : Set (J→I→ℝ) := Subtype.val '' K
    have hK' : IsCompact K' := hK.image continuous_subtype_val
    have hB' : ∀ P'∈K',∀ j,diameterBudget P' C j≤B := by
      rintro P' ⟨P,_,rfl⟩
      exact P.property
    let S : Set (State I) := Set.range (fun v : admissible s maxLetter=>embedState v.val.val)
    have hS : ∀ c₀∈S,validSlope c₀ ∧ ∀ i,0≤(c₀ i).1 := by
      rintro c₀ ⟨v,rfl⟩
      exact ⟨embedded_validSlope v.val.val,fun i=>(stateSpace_delays s _ v.val v.property i).1⟩
    have hLow : ∀ P∈K',∀ c₀∈S,∀ (r : ℝ),0≤r→∀ (i : ℕ) (x : Path m),
      D₀*r-M≤averageEntropy P C B μ g r (advance s hδ hD ((i:ℝ)*r) c₀ x) := by
      rintro P' ⟨P,hP,rfl⟩ c₀ ⟨v,rfl⟩ r hr i x
      exact uniform_state_after_clock C B μ g s hs₀ hδ hD maxLetter hMax D₀ M K hRate
        P hP v r ((i:ℝ)*r) hr (mul_nonneg (Nat.cast_nonneg _) hr) x
    obtain ⟨A,c,hA,hc,hRes⟩ := compact_calendar_exponential_tail C B μ g e σ hδ hE s b hD hMaps hde hs hs₀
      K' hK' hB' u v₀ D₀ M hu huv hvD hM S hS hLow
    refine ⟨A,c,hA,hc,fun t ht v=>?_⟩
    obtain ⟨U,hU,hMass,hAll⟩ := hRes t ht (embedState v.val.val) ⟨v,rfl⟩
    exact ⟨U,hU,hMass,fun cal hc P hP=>hAll cal hc P.val ⟨P,hP,rfl⟩⟩
  · refine ⟨1,1,by norm_num,by norm_num,fun t _ _=>⟨∅,MeasurableSet.empty,?_,?_⟩⟩
    · simp only [measureReal_empty,one_mul]
      exact (Real.exp_pos _).le
    · exact fun _ _ P hP=>False.elim (hN ⟨P,hP⟩)

end MultiplicativeConvolutions.CompactFamilyOriginalCalendarTail
