import MultiplicativeConvolutions.GlobalOriginalRate
import MultiplicativeConvolutions.OriginalCalendarConcentrationLemma

/-! Both conclusions of the calendar lemma on an arbitrary compact family of matrices and the actual intrinsic rate, without supplying a budget or an entropy-limit/semicontinuity certificate. -/
noncomputable section
namespace MultiplicativeConvolutions.GlobalCalendarConcentration
open MultiplicativeConvolutions.GlobalOriginalRate MultiplicativeConvolutions.IntrinsicPrefixRate
open MultiplicativeConvolutions.OriginalCalendarConcentrationLemma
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
    [∀ i,NeZero (m i)] (C : ∀ i,CodingData (E i) (m i))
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
theorem compact_original_calendar (K : Set (J→I→ℝ)) (hK : IsCompact K) (u : ℝ) (hu : 0≤u)
    (hD₀ : ∀ P∈K,u < intrinsic C μ g s e hδ hE p H P) :
    let κ := productPosterior (fun p : I×ℕ=>μ p.1) (fun p=>g p.1)
    ∃ (B : ℕ) (A c : ℝ),(∀ P∈K,∀ j,diameterBudget P C j≤B) ∧ 0<A ∧ 0<c ∧ ∀ (t : ℝ),0≤t→∀ v : admissible s maxLetter,
      (∃ U : Set (Flat V),MeasurableSet U ∧ (calLaw μ g).real U≤A*Real.exp (-c*t) ∧
        ∀ cal∉U,∀ P∈K,u*t≤calEntropy P C B μ g t (embedState v.val.val) cal) ∧
      (∀ P∈K,∃ G : Set (Flat V×Letters m),MeasurableSet G ∧
        (∫⁻ cal,κ cal {x | (cal,x)∉G} ∂calLaw μ g).toReal≤A*Real.exp (-c*t) ∧
        ∀ cal,∀ y : J→ℝ,
          ((κ cal).restrict {x | (cal,x)∈G}).map (obs P C (embedState v.val.val))
            {z | coordinateHit t y z}≤ENNReal.ofReal (Real.exp (-(u*t)))) := by
  intro κ
  obtain ⟨B,L,hL,rfl⟩:=compact_lift C K hK
  let D (P : Budget (J:=J) C B):=intrinsic C μ g s e hδ hE p H P.val
  have hLc:=intrinsic_lowerSemicontinuous (J:=J) C B μ g s hs₀ e σ hde hs hδ hD hE b hMaps p hp hp1 hμ H hW
  have ht (P : Budget (J:=J) C B):=(intrinsic_original_rate C B μ g s hs₀ e σ hde hs hδ hD hE b hMaps p hp hp1 hμ H hW P).1
  obtain ⟨A,c,hA,hc,hr⟩:=original_calendar_concentration_lemma C B μ g s hs₀ e σ hde hs hδ hD hE b hMaps maxLetter hMax p hp hp1 hμ H hW
    D hLc (fun P=>(ht P).comp tendsto_natCast_atTop_atTop) L hL u hu (fun P hP=>hD₀ P.val (mem_image_of_mem _ hP))
  refine ⟨B,A,c,?_,hA,hc,?_⟩
  · rintro _ ⟨P,_,rfl⟩
    exact P.property
  intro t ht' v
  obtain ⟨⟨U,hU,hm,ha⟩,hg⟩:=hr t ht' v
  refine ⟨⟨U,hU,hm,?_⟩,?_⟩
  · rintro cal hcal _ ⟨P,hP,rfl⟩
    exact ha cal hcal P hP
  · rintro _ ⟨P,hP,rfl⟩
    exact hg P hP
end MultiplicativeConvolutions.GlobalCalendarConcentration
