import MultiplicativeConvolutions.AveragedTaggedIncrement
import MultiplicativeConvolutions.SelectedShiftTelescope
import MultiplicativeConvolutions.UniformAnnulusCover
import MultiplicativeConvolutions.CompactStrictReadout

/-! The original stationary process: after choosing the approximation tolerance, an odd common denominator controls all linearly many refinement steps. -/
noncomputable section
namespace MultiplicativeConvolutions.OriginalTaggedTelescope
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
open MultiplicativeConvolutions.UniformAnnulusCover
open MultiplicativeConvolutions.AveragedTaggedIncrement
open MultiplicativeConvolutions.SelectedShiftTelescope
open MultiplicativeConvolutions.ActualPhysicalStationarity
set_option maxHeartbeats 1700000 in
include hs₀ hδ hD hMax hde hs hE hMaps hp hp1 hμ hW in
theorem strict_tagged_telescope
    (D : Budget (J:=J) C B→ℝ) (hDlc : LowerSemicontinuous D)
    (hLimit : ∀ P,Tendsto (fun n : ℕ=>steadyEntropy P.val C B μ g s p H n/(n:ℝ)) atTop (𝓝 (D P)))
    (P : Budget (J:=J) C B)
    (hRate : Tendsto (fun r : ℝ=>steadyEntropy P.val C B μ g s p H r/r) atTop (𝓝 (D P)))
    (hD₀ : 0≤D P) (hStrict : CompactStrictReadout.strictReadout C B P D)
    (hTrans : ∀ z : J→ℝ,(∃ j,0 < |z j|)→∃ R : Budget (J:=J) C B,
      R.val=projectedObservation P.val (transverse z))
    (K : ℝ) (hK : 0≤K) :
    let Q := (normalized s p H).prod (calLaw μ g)
    let F := physicalCalendarPair (V:=V) s
    ∀ ε>0,∃ q : ℕ,Odd q ∧ 0<q ∧ ∃ N : ℕ,∀ n≥N,∀ L : ℕ,(L:ℝ)≤K*(n:ℝ)→
      (meanTagged P.val C μ g e hδ hE Q F n ((2:ℝ)^L) q-
        meanTagged P.val C μ g e hδ hE Q F n 1 q)/(q:ℝ) ≤ ε*(n:ℝ) := by
  intro Q F
  haveI : IsProbabilityMeasure (normalized s p H) := normalized_probability s p
    (fun i j=>(hp i j).le) hp1 hδ hD hW H
  haveI : IsProbabilityMeasure Q := by unfold Q; infer_instance
  have hF : Measurable F := measurable_physicalCalendarPair s
  have hPos : ∀ᵐ x ∂Q,∀ i,0≤((F x).1 i).1 :=
    (Measure.quasiMeasurePreserving_fst (μ:=normalized s p H) (ν:=calLaw μ g)).ae (normalized_nonnegative_ae s p H)
  let cover (d : ℝ) (n j : ℕ) := ∫ x, originalCover P.val C μ g e hδ hE n (d/(2:ℝ)^j) (1/(2:ℝ)^j) (F x) ∂Q
  let S (q n j : ℕ) := meanTagged P.val C μ g e hδ hE Q F n ((2:ℝ)^j) q/(q:ℝ)
  have hcov (d : ℝ) (hd : 0<d) (β : ℝ) (hβ : 0<β) : ∃ j₀ : ℕ,∀ j≥j₀,∀ n,cover d n j≤β := by
    obtain ⟨j₀,hj⟩ := strict_dyadic_annulus_cover C B μ g s hs₀ e σ hde hs hδ hD hE b hMaps maxLetter hMax
      p hp hp1 hμ H hW D hDlc hLimit P hRate hD₀ hStrict d hd 1
      (fun z hz=>hTrans z (by obtain ⟨j,h⟩ := hz.2;exact ⟨j,hd.trans_le h⟩)) β hβ
    exact ⟨j₀,fun j h n=>by simpa only [Nat.cast_one] using hj j h (n:ℝ) (Nat.cast_nonneg n)⟩
  have hone (d : ℝ) (n j : ℕ) : cover d n j≤1 := by
    let f := originalCover P.val C μ g e hδ hE n (d/(2:ℝ)^j) (1/(2:ℝ)^j) ∘ F
    have hB (x) : 0≤f x ∧ f x≤1 := cover_band P.val C μ g
      (calCut e hδ hE n (fun i=>((F x).1 i).1) (F x).2) n _ _ _
    have hi : Integrable f Q := Integrable.of_bound
      ((measurable_originalCover P.val C μ g e hδ hE n _ _).comp hF).aestronglyMeasurable 1
      (Eventually.of_forall fun x=>by rw [Real.norm_of_nonneg (hB x).1];exact (hB x).2)
    exact (integral_mono hi (integrable_const (1:ℝ)) (fun x=>(hB x).2)).trans_eq (by simp)
  have hinc (q : ℕ) (hq : Odd q) (hq₀ : 0<q) (d : ℝ) (hd : 0<d) (hS : 4*d<1/(q:ℝ))
      (r : ℝ) (hr : 0<r) (hr' : r<1) (n j : ℕ) :
      S q n (j+1)-S q n j ≤ -Real.log (1-r)+(cover d n j+(Fintype.card J:ℝ)/q)*
        ((Fintype.card J:ℝ)*Real.log 2-Real.log r) := by
    have h := original_mean_increment P.val C μ g e hδ hE Q F hF hPos n d ((2:ℝ)^j) hd (by positivity)
      q hq hS r hr hr'
    let C₀ := (Fintype.card J:ℝ)*Real.log 2-Real.log r
    let b₀ := -Real.log (1-r)
    let U := meanTagged P.val C μ g e hδ hE Q F n (2*(2:ℝ)^j) q
    let V₀ := meanTagged P.val C μ g e hδ hE Q F n ((2:ℝ)^j) q
    change U-V₀≤(q:ℝ)*b₀+((q:ℝ)*cover d n j+(Fintype.card J:ℝ))*C₀ at h
    have hq' : 0<(q:ℝ) := by exact_mod_cast hq₀
    change _/(q:ℝ)-_/(q:ℝ)≤_
    rw [pow_succ',←sub_div,div_le_iff₀ hq']
    apply h.trans
    change (q:ℝ)*b₀+((q:ℝ)*cover d n j+(Fintype.card J:ℝ))*C₀ ≤ (b₀+(cover d n j+(Fintype.card J:ℝ)/q)*C₀)*(q:ℝ)
    apply le_of_eq
    field_simp
  intro ε hε
  obtain ⟨q,hq,hq₀,N,hN⟩ := selected_shift_telescope (Fintype.card J) S cover hcov hone hinc K hK ε hε
  exact ⟨q,hq,hq₀,N,fun n hn L hL=>by simpa only [S,pow_zero,sub_div] using hN n hn L hL⟩

end MultiplicativeConvolutions.OriginalTaggedTelescope
