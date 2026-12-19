import MultiplicativeConvolutions.OriginalCalendarConcentrationLemma
import MultiplicativeConvolutions.RootAdmissibleState
import MultiplicativeConvolutions.IntrinsicPrefixRate
import MultiplicativeConvolutions.CompactFamilyOriginalSmallBall
import MultiplicativeConvolutions.CompactFamilyOriginalCalendarTail
import MultiplicativeConvolutions.OriginalCalendarSmallBall
import MultiplicativeConvolutions.CompactCalendarExponentialTail
import MultiplicativeConvolutions.CompactFamilyOriginalEntropyLower
import Mathlib.Topology.Semicontinuity.Basic
/-! The actual clock lower entropy estimate is uniform over compact
families of observations. Around each observation the SAME continuous
minorant works, so its original-clock Cesaro time is uniform there.
A finite subcover makes the offset error uniform over the whole family. -/
noncomputable section
namespace MultiplicativeConvolutions.IntrinsicRetainedCalendar
open MultiplicativeConvolutions.OriginalCalendarConcentrationLemma MultiplicativeConvolutions.RootAdmissibleState
open MultiplicativeConvolutions.IntrinsicPrefixRate MultiplicativeConvolutions.ActualBoundedFinalStates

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
open MultiplicativeConvolutions.CompactFamilyOriginalCalendarTail
open MultiplicativeConvolutions.OriginalCalendarSmallBall
open MultiplicativeConvolutions.IndependentCalendarPosterior
open MultiplicativeConvolutions.ActualAffineCalendarCoding
open MultiplicativeConvolutions.CalendarGeometryHit
open MultiplicativeConvolutions.CompactFamilyOriginalSmallBall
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





include hs₀ hδ hD hMax hde hs hE hMaps hp hp1 hμ hW in
theorem true_retained (K : Set (Budget (J:=J) C B)) (hK : IsCompact K) (u : ℝ) (hu : 0≤u)
    (hD₀ : ∀ P∈K,u < intrinsic C μ g s e hδ hE p H P.val) :
    let κ := productPosterior (fun p : I×ℕ=>μ p.1) (fun p=>g p.1)
    ∃ A c : ℝ,0<A ∧ 0<c ∧ ∀ {R t : ℝ},1≤R→0≤t→∀ (x : Path m) (P : Budget (J:=J) C B), P∈K →
      ∃ G : Set (Flat V×Letters m),MeasurableSet G ∧
        (∫⁻ cal,κ cal {w | (cal,w)∉G} ∂calLaw μ g).toReal≤A*R^(-c) ∧
        ∀ cal,∀ y : J→ℝ,
          ((κ cal).restrict {w | (cal,w)∈G}).map (obs P.val C (advance s hδ hD t (origin I) x))
            {z | coordinateHit (Real.log R) y z}≤ENNReal.ofReal (R^(-u)) := by
  intro κ
  let D (P : Budget (J:=J) C B):=intrinsic C μ g s e hδ hE p H P.val
  have hlc:=intrinsic_lowerSemicontinuous (J:=J) C B μ g s hs₀ e σ hde hs hδ hD hE b hMaps p hp hp1 hμ H hW
  have hlim:=intrinsic_original_rate (J:=J) C B μ g s hs₀ e σ hde hs hδ hD hE b hMaps p hp hp1 hμ H hW
  obtain ⟨A,c,hA,hc,h⟩ := original_calendar_concentration_lemma C B μ g s hs₀ e σ hde hs hδ hD hE b hMaps
    maxLetter hMax p hp hp1 hμ H hW D hlc (fun P=>(hlim P).1.comp tendsto_natCast_atTop_atTop) K hK u hu hD₀
  refine ⟨A,c,hA,hc,?_⟩
  intro R t hR ht x P hP
  obtain ⟨v,hv⟩:=root_state s hs₀ hδ hD maxLetter hMax x ht
  obtain ⟨G,hG,hbad,hball⟩:=(h (Real.log R) (Real.log_nonneg hR) v).2 P hP
  have hRp:=zero_lt_one.trans_le hR
  refine ⟨G,hG,?_,?_⟩
  · rw [Real.rpow_def_of_pos hRp, mul_comm (Real.log R) (-c)];exact hbad
  · intro cal y
    rw [←hv,Real.rpow_def_of_pos hRp,show Real.log R * -u= -(u*Real.log R) by ring]
    exact hball cal y
end MultiplicativeConvolutions.IntrinsicRetainedCalendar
