import MultiplicativeConvolutions.StationaryMiddleCover
import MultiplicativeConvolutions.CompactStrictReadout

/-! The mass of a maximal matching cover of equal-weight annulus edges tends
to zero uniformly in the actual observation duration. -/
noncomputable section
namespace MultiplicativeConvolutions.UniformAnnulusCover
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


open MultiplicativeConvolutions.CompactFamilyOriginalCalendarTail
open MultiplicativeConvolutions.JointUniformCalendarTail


open MultiplicativeConvolutions.JointCompactOriginalCalendarTail
open MultiplicativeConvolutions.CompactCalendarBlockConcentration
open MultiplicativeConvolutions.DependentCalendarActualCut
open MultiplicativeConvolutions.ActualAffineCalendarCoding
open MultiplicativeConvolutions.HaarCalendarTailEvent
open MultiplicativeConvolutions.HaarTransportJointException
open MultiplicativeConvolutions.OriginalProjectedConditionalGrid
open MultiplicativeConvolutions.JointCalendarRunMeasurable
open MultiplicativeConvolutions.CalendarBlockEntropySum
open MultiplicativeConvolutions.FiniteEntropyConditioning
open MultiplicativeConvolutions.ActualObservationChain
open MultiplicativeConvolutions.PathwiseCalendarEntropyBlock
open MultiplicativeConvolutions.IndependentCalendarPosterior


open MultiplicativeConvolutions.HaarProjectedDisplacementLower
open MultiplicativeConvolutions.HaarDisplacementUpperTail
open MultiplicativeConvolutions.HaarDisplacementUpperTailAllRates
open MultiplicativeConvolutions.HaarNestedDisplacementEntropy
open MultiplicativeConvolutions.OriginalPointwiseDisplacementDeficit


open MultiplicativeConvolutions.HaarDisplacementDeficit
open MultiplicativeConvolutions.DisplacementLargeScale
open MultiplicativeConvolutions.OriginalDisplacementExclusion
open MultiplicativeConvolutions.DisplacementForcesEntropy
open MultiplicativeConvolutions.TransverseProjectionFamily


open MultiplicativeConvolutions.HaarUniformDisplacementExclusion
open MultiplicativeConvolutions.HaarCalendarJumpScore
open MultiplicativeConvolutions.HaarDecodedCalendarTail
open MultiplicativeConvolutions.HaarShiftWindowSelection
open MultiplicativeConvolutions.AverageConditionalJumpProbability
open MultiplicativeConvolutions.JumpShiftResolution
open MultiplicativeConvolutions.OriginalCalendarJumpInequality
open MultiplicativeConvolutions.OriginalShiftedPrefixChannel
open MultiplicativeConvolutions.ShiftedActualCalendarInformation
open MultiplicativeConvolutions.HaarShiftedPrefixInformation
open MultiplicativeConvolutions.CalendarExactInformationMeasurable
open MultiplicativeConvolutions.HaarExactCalendarInformation


open MultiplicativeConvolutions.HaarOriginalJumpBound
open MultiplicativeConvolutions.OriginalExchangeInformationGrowth

open MultiplicativeConvolutions.HaarCommonJumpWindow
open MultiplicativeConvolutions.OriginalMiddleMatching
open MultiplicativeConvolutions.StationaryMiddleCover
set_option maxHeartbeats 1700000 in
include hs₀ hδ hD hMax hde hs hE hMaps hp hp1 hμ hW in
theorem original_uniform_annulus_cover
    (D : Budget (J:=J) C B→ℝ) (hDlc : LowerSemicontinuous D)
    (hLimit : ∀ P,Tendsto (fun n : ℕ=>steadyEntropy P.val C B μ g s p H n/(n:ℝ)) atTop (𝓝 (D P)))
    (K : Set (Budget (J:=J) C B)) (hK : IsCompact K) (P : Budget (J:=J) C B)
    (hRate : Tendsto (fun r : ℝ=>steadyEntropy P.val C B μ g s p H r/r) atTop (𝓝 (D P)))
    (hD₀ : 0≤D P) (hGap : ∀ R∈K,D P-1<D R)
    (d : ℝ) (hd : 0<d) (M T₀ : ℕ) (hT₀ : (3:ℝ)≤(T₀:ℝ)*d)
    (hAnn : ∀ z∈boxAnnulus (J:=J) d M,∃ R∈K,R.val=projectedObservation P.val (transverse z)) :
    ∀ ε>0,∃ R₀>0,∀ R≥R₀,∀ n≥0,
      (∫ x,originalCover P.val C μ g e hδ hE n (d/Real.exp R) ((M:ℝ)/Real.exp R)
        (physicalCalendarPair s x) ∂(normalized s p H).prod (calLaw μ g))≤ε := by
  intro ε hε
  obtain ⟨U,hU,hWin⟩ := original_common_small_jump_window C B μ g s hs₀ e σ hde hs hδ hD hE
    b hMaps maxLetter hMax p hp hp1 hμ H hW D hDlc hLimit K hK P hRate hD₀ hGap d (ε/2)
    hd (half_pos hε) M T₀ hT₀ hAnn
  refine ⟨4*U,by positivity,?_⟩
  intro R hR n hn
  have hT : U≤R/4 := by linarith
  have hR₀ : 0≤R := by linarith
  obtain ⟨t,ht₁,ht₂,hJ⟩ := hWin (R/4) hT (n+R) (add_nonneg hn hR₀)
  have ht : 0≤t := by linarith
  let G := normalized s p H
  let Q := G.prod (calLaw μ g)
  haveI : IsProbabilityMeasure G :=
    normalized_probability s p (fun i j=>(hp i j).le) hp1 hδ hD hW H
  have hC : ∀ᵐ x ∂Q,supportedCalendar μ g x.2 :=
    (Measure.quasiMeasurePreserving_snd (μ:=G) (ν:=calLaw μ g)).ae (supportedCalendar_ae μ g)
  have hLaw := haar_calendarStep_preserves_joint_law μ g s e σ hδ hD hE hde hs hs₀ p hp hp1 hμ H hW t ht
  have hBound := cover_le_of_jump_bound P.val C μ g s b e σ hMaps hs hδ hE n t R d M
    (2*(ε/2)) (by linarith) hn hd Q hC hLaw hJ
  simpa only [show 2*(ε/2)=ε by ring] using hBound

set_option maxHeartbeats 1700000 in
include hs₀ hδ hD hMax hde hs hE hMaps hp hp1 hμ hW in
theorem strict_dyadic_annulus_cover
    (D : Budget (J:=J) C B→ℝ) (hDlc : LowerSemicontinuous D)
    (hLimit : ∀ P,Tendsto (fun n : ℕ=>steadyEntropy P.val C B μ g s p H n/(n:ℝ)) atTop (𝓝 (D P)))
    (P : Budget (J:=J) C B)
    (hRate : Tendsto (fun r : ℝ=>steadyEntropy P.val C B μ g s p H r/r) atTop (𝓝 (D P)))
    (hD₀ : 0≤D P) (hStrict : CompactStrictReadout.strictReadout C B P D)
    (d : ℝ) (hd : 0<d) (M : ℕ)
    (hAnn : ∀ z∈boxAnnulus (J:=J) d M,∃ R : Budget (J:=J) C B,R.val=projectedObservation P.val (transverse z)) :
    ∀ ε>0,∃ j₀ : ℕ,∀ j≥j₀,∀ n≥0,
      (∫ x,originalCover P.val C μ g e hδ hE n (d/(2:ℝ)^j) ((M:ℝ)/(2:ℝ)^j)
        (physicalCalendarPair s x) ∂(normalized s p H).prod (calLaw μ g))≤ε := by
  obtain ⟨K,hK,hGap,hFam⟩ := CompactStrictReadout.exists_compact_transverse_readout_family C B P d M hd D hStrict hAnn
  obtain ⟨T₀,hT⟩ := exists_nat_ge (3/d)
  intro ε hε
  obtain ⟨R₀,_,hR⟩ := original_uniform_annulus_cover C B μ g s hs₀ e σ hde hs hδ hD hE
    b hMaps maxLetter hMax p hp hp1 hμ H hW D hDlc hLimit K hK P hRate hD₀ hGap
    d hd M T₀ ((div_le_iff₀ hd).mp hT) hFam ε hε
  have hlog : 0<Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨j₀,hj₀⟩ := exists_nat_ge (R₀/Real.log 2)
  refine ⟨j₀,fun j hj n hn=>?_⟩
  have hScale : R₀≤(j:ℝ)*Real.log 2 :=
    (div_le_iff₀ hlog).mp (hj₀.trans (by exact_mod_cast hj))
  have hExp : Real.exp ((j:ℝ)*Real.log 2)=(2:ℝ)^j := by
    rw [Real.exp_nat_mul,Real.exp_log (by norm_num)]
  simpa only [hExp] using hR _ hScale n hn

end MultiplicativeConvolutions.UniformAnnulusCover
