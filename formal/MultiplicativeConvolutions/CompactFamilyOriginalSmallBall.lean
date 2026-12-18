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
namespace MultiplicativeConvolutions.CompactFamilyOriginalSmallBall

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
theorem finite_positive_minimum (hp : ∀ i j,0<p i j) :
    ∃ q : ℝ,0<q ∧ q≤1 ∧ ∀ i j,q≤p i j := by
  let F := insert (1:ℝ) (Finset.univ.image (fun x : Σ i,Fin (m i)=>p x.1 x.2))
  have hN : F.Nonempty := ⟨1,Finset.mem_insert_self _ _⟩
  refine ⟨F.min' hN,?_,Finset.min'_le F 1 (Finset.mem_insert_self _ _),?_⟩
  · have h := Finset.min'_mem F hN
    rcases Finset.mem_insert.mp h with e|e
    · rw [e]; norm_num
    · obtain ⟨⟨i,j⟩,_,hEq⟩ := Finset.mem_image.mp e
      rw [←hEq]
      exact hp i j
  · intro i j
    exact Finset.min'_le F _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨i,j⟩,Finset.mem_univ _,rfl⟩))

set_option maxHeartbeats 1900000 in
include hs₀ hδ hD hMax hde hs hE hMaps hp hp1 hμ hW in
theorem original_calendar_small_ball_uniform
    (D : Budget (J:=J) C B→ℝ) (hDlc : LowerSemicontinuous D)
    (hLimit : ∀ P,Tendsto (fun n : ℕ=>steadyEntropy P.val C B μ g s p H n/(n:ℝ)) atTop (𝓝 (D P)))
    (K : Set (Budget (J:=J) C B)) (hK : IsCompact K) (u : ℝ) (hu : 0≤u) (hD₀ : ∀ P∈K,u<D P) :
    ∃ A c : ℝ,0<A ∧ 0<c ∧ ∀ P∈K,∀ (t : ℝ),0≤t→∀ v : admissible s maxLetter,
      ∃ G : Set (Flat V×Letters m),MeasurableSet G ∧
        (∫⁻ cal,productPosterior (fun p : I×ℕ=>μ p.1) (fun p=>g p.1) cal
          {x | (cal,x)∉G} ∂calLaw μ g).toReal≤A*Real.exp (-c*t) ∧
        ∀ cal y,(productPosterior (fun p : I×ℕ=>μ p.1) (fun p=>g p.1) cal).restrict
          {x | (cal,x)∈G} {x | coordinateHit t y (obs P.val C (embedState v.val.val) x)}≤
            ENNReal.ofReal (Real.exp (-(u*t))) := by
  classical
  by_cases hN : K.Nonempty
  · obtain ⟨P₀,hP₀,hMin⟩ := (hDlc.lowerSemicontinuousOn K).exists_isMinOn hN hK
    obtain ⟨D₀,huD,hDmin⟩ := exists_between (hD₀ P₀ hP₀)
    obtain ⟨v₀,huv,hvD⟩ := exists_between huD
    obtain ⟨M,hM,hRate⟩ := uniform_rate_original_compact C B μ g s hs₀ e σ hde hs hδ hD hE
      b hMaps maxLetter hMax p hp hp1 hμ H hW D hLimit K hK D₀ (hu.trans huD.le)
      (fun P hP=>hDmin.trans_le (hMin hP))
    obtain ⟨q,hq,hq₁,hqmin⟩ := finite_positive_minimum p hp
    have hAtom (i : I) (j : Fin (m i)) : ENNReal.ofReal q≤μ i {j} :=
      by rw [hμ]; exact ENNReal.ofReal_le_ofReal (hqmin i j)
    let S : Set (State I) := Set.range (fun v : admissible s maxLetter=>embedState v.val.val)
    have hS : ∀ c₀∈S,validSlope c₀ ∧ ∀ i,0≤(c₀ i).1 := by
      rintro c₀ ⟨v,rfl⟩
      exact ⟨embedded_validSlope v.val.val,fun i=>(stateSpace_delays s _ v.val v.property i).1⟩
    have hLow : ∀ P∈K,∀ c₀∈S,∀ (r : ℝ),0≤r→∀ (i : ℕ) (x : Path m),
      D₀*r-M≤averageEntropy P.val C B μ g r (advance s hδ hD ((i:ℝ)*r) c₀ x) := by
      rintro P hP c₀ ⟨v,rfl⟩ r hr i x
      exact uniform_state_after_clock C B μ g s hs₀ hδ hD maxLetter hMax D₀ M K hRate
        P hP v r ((i:ℝ)*r) hr (mul_nonneg (Nat.cast_nonneg _) hr) x
    -- The constants below depend only on the common entropy margin,
    -- atom bound, coordinate bounds, and dimensions, not on P.
    let K' : Set (J→I→ℝ) := Subtype.val '' K
    have hB' : ∀ P'∈K',∀ j,diameterBudget P' C j≤B := by
      rintro P' ⟨P,_,rfl⟩
      exact P.property
    have hLow' : ∀ P∈K',∀ c₀∈S,∀ (r : ℝ),0≤r→∀ (i : ℕ) (x : Path m),
      D₀*r-M≤averageEntropy P C B μ g r (advance s hδ hD ((i:ℝ)*r) c₀ x) := by
      rintro P' ⟨P,hP,rfl⟩
      exact hLow P hP
    obtain ⟨A,c,hA,hc,hRes⟩ := original_small_ball_uniform_family_of_drift C B μ g e σ hδ hE s b hMaps hde hs hs₀ hD
      K' hB' q hq hq₁ hAtom u v₀ D₀ M hu huv hvD hM S hS hLow'
    exact ⟨A,c,hA,hc,fun P hP t ht v=>hRes P.val ⟨P,hP,rfl⟩ t ht (embedState v.val.val) ⟨v,rfl⟩⟩
  · refine ⟨1,1,by norm_num,by norm_num,fun P hP=>False.elim (hN ⟨P,hP⟩)⟩

end MultiplicativeConvolutions.CompactFamilyOriginalSmallBall
