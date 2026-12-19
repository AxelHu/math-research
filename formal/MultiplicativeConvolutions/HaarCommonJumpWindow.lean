import MultiplicativeConvolutions.HaarOriginalJumpBound

/-! One common small-jump observation time works for all measurable
self-couplings of the actual stopped prefix. -/
noncomputable section
namespace MultiplicativeConvolutions.HaarCommonJumpWindow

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

set_option maxHeartbeats 1700000 in
include hs₀ hδ hD hMax hde hs hE hMaps hp hp1 hμ hW in
theorem original_common_small_jump_window
    (D : Budget (J:=J) C B→ℝ) (hDlc : LowerSemicontinuous D)
    (hLimit : ∀ P,Tendsto (fun n : ℕ=>steadyEntropy P.val C B μ g s p H n/(n:ℝ)) atTop (𝓝 (D P)))
    (K : Set (Budget (J:=J) C B)) (hK : IsCompact K) (P : Budget (J:=J) C B)
    (hRate : Tendsto (fun r : ℝ=>steadyEntropy P.val C B μ g s p H r/r) atTop (𝓝 (D P)))
    (hD₀ : 0≤D P) (hGap : ∀ R∈K,D P-1<D R)
    (d η : ℝ) (hd : 0<d) (hη : 0<η) (M T₀ : ℕ) (hT₀ : (3:ℝ)≤(T₀:ℝ)*d)
    (hAnn : ∀ z∈boxAnnulus (J:=J) d M,∃ R∈K,R.val=projectedObservation P.val (transverse z)) :
    ∃ U>0,∀ T≥U,∀ τ≥0,∃ t,T≤t ∧ t≤3*T ∧
      let Q := (normalized s p H).prod (calLaw μ g)
      ∀ π : ∀ x : clockGroup s×Flat V,JumpWord e hδ hE s τ x→JumpWord e hδ hE s τ x→ℝ,
        (∀ x w w',0≤π x w w')→
        (∀ x w,(∑ w',π x w w')=stoppedPrefixWeight μ g (jumpCut e hδ hE s τ x) x.2 w)→
        (∀ x w',(∑ w,π x w w')=stoppedPrefixWeight μ g (jumpCut e hδ hE s τ x) x.2 w')→
        Measurable (conditionalJumpProbability P.val C e hδ hE s τ t d M π)→
        (∫ x,conditionalJumpProbability P.val C e hδ hE s τ t d M π x ∂Q)≤2*η := by
  obtain ⟨N,q,hN,hq,a,ha,hJ⟩ := original_haar_jump_bound C B μ g s hs₀ e σ hde hs hδ hD hE
    b hMaps maxLetter hMax p hp hp1 hμ H hW D hDlc hLimit K hK P hRate hD₀ hGap d η hd hη M T₀ hT₀ hAnn
  let b₀ := Real.log ((q:ℝ)^2+1)
  have hb₀ : 0<b₀ := Real.log_pos (by
    have hq' : (0:ℝ)<q := by exact_mod_cast hq
    nlinarith only [sq_pos_of_pos hq'])
  obtain ⟨T₁,hT₁,hWin⟩ := original_haar_common_small_shift_window P.val C B P.property μ g e σ hδ hE
    s hde hs hD hs₀ p hp hp1 hμ H hW b hMaps maxLetter hMax D hLimit hRate b₀ η a⁻¹ hb₀ hη
      (inv_pos.mpr ha) q
  refine ⟨max T₁ (Real.log N),hT₁.trans_le (le_max_left _ _),?_⟩
  intro T hT τ hτ
  obtain ⟨t,ht₀,ht₁,hInc⟩ := hWin T ((le_max_left _ _).trans hT) τ hτ
  have ht : T≤t := by linarith only [ht₀,hb₀]
  refine ⟨t,ht,by linarith only [ht₁,hb₀],?_⟩
  intro Q π hpπ hπ₁ hπ₂ hM
  have hTN : Real.log (N:ℝ)≤t := ((le_max_right _ _).trans hT).trans ht
  have hJ' := hJ τ t hτ hTN π hpπ hπ₁ hπ₂ hM
  have hI : (steadyUniformShiftInfo P.val C B μ g e hδ hE s p H τ (t+b₀) q-
        steadyUniformShiftInfo P.val C B μ g e hδ hE s p H τ (t-b₀) q)/a≤η := by
    rw [div_eq_mul_inv,mul_comm]
    exact hInc
  exact hJ'.trans (by linarith only [hI])

end MultiplicativeConvolutions.HaarCommonJumpWindow
