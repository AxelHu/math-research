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
namespace MultiplicativeConvolutions.OriginalCalendarConcentrationLemma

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




/-! The two estimates of the original concentration lemma, with
the second stated for the pushed-forward retained submeasure. -/

set_option maxHeartbeats 1400000 in
include hs₀ hδ hD hMax hde hs hE hMaps hp hp1 hμ hW in
theorem original_calendar_concentration_lemma
    (D : Budget (J:=J) C B→ℝ) (hDlc : LowerSemicontinuous D)
    (hLimit : ∀ P,Tendsto (fun n : ℕ=>steadyEntropy P.val C B μ g s p H n/(n:ℝ)) atTop (𝓝 (D P)))
    (K : Set (Budget (J:=J) C B)) (hK : IsCompact K) (u : ℝ) (hu : 0≤u) (hD₀ : ∀ P∈K,u<D P) :
    let κ := productPosterior (fun p : I×ℕ=>μ p.1) (fun p=>g p.1)
    ∃ A c : ℝ,0<A ∧ 0<c ∧ ∀ (t : ℝ),0≤t→∀ v : admissible s maxLetter,
      (∃ U : Set (Flat V),MeasurableSet U ∧ (calLaw μ g).real U≤A*Real.exp (-c*t) ∧
        ∀ cal∉U,∀ P∈K,u*t≤calEntropy P.val C B μ g t (embedState v.val.val) cal) ∧
      (∀ P∈K,∃ G : Set (Flat V×Letters m),MeasurableSet G ∧
        (∫⁻ cal,κ cal {x | (cal,x)∉G} ∂calLaw μ g).toReal≤A*Real.exp (-c*t) ∧
        ∀ cal,∀ y : J→ℝ,
          ((κ cal).restrict {x | (cal,x)∈G}).map (obs P.val C (embedState v.val.val))
            {z | coordinateHit t y z}≤ENNReal.ofReal (Real.exp (-(u*t)))) := by
  intro κ
  obtain ⟨A₁,c₁,hA₁,hc₁,hE₁⟩ := original_calendar_concentration_uniform C B μ g s hs₀ e σ hde hs hδ hD hE
    b hMaps maxLetter hMax p hp hp1 hμ H hW D hDlc hLimit K hK u hu hD₀
  obtain ⟨A₂,c₂,hA₂,hc₂,hE₂⟩ := original_calendar_small_ball_uniform C B μ g s hs₀ e σ hde hs hδ hD hE
    b hMaps maxLetter hMax p hp hp1 hμ H hW D hDlc hLimit K hK u hu hD₀
  let A := max A₁ A₂
  let c := min c₁ c₂
  refine ⟨A,c,hA₁.trans_le (le_max_left _ _),lt_min hc₁ hc₂,?_⟩
  intro t ht v
  have hMajor (a d : ℝ) (ha : 0≤a) (hA : a≤A) (hd : c≤d) :
      a*Real.exp (-d*t)≤A*Real.exp (-c*t) := by
    have he : Real.exp (-d*t)≤Real.exp (-c*t) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hd) ht)
    exact mul_le_mul hA he (Real.exp_pos _).le (ha.trans hA)
  constructor
  · obtain ⟨U,hU,hMass,hGood⟩ := hE₁ t ht v
    exact ⟨U,hU,hMass.trans (hMajor A₁ c₁ hA₁.le (le_max_left _ _) (min_le_left _ _)),hGood⟩
  · intro P hP
    obtain ⟨G,hG,hLoss,hGood⟩ := hE₂ P hP t ht v
    refine ⟨G,hG,hLoss.trans (hMajor A₂ c₂ hA₂.le (le_max_right _ _) (min_le_right _ _)),?_⟩
    intro cal y
    have hM : Measurable (obs P.val C (embedState v.val.val)) :=
      (measurable_obs P.val C).comp (measurable_const.prodMk measurable_id)
    have hY : MeasurableSet {z : J→ℝ | coordinateHit t y z} :=
      measurableSet_coordinateHit_preimage id measurable_id t y
    rw [Measure.map_apply hM hY]
    exact hGood cal y

end MultiplicativeConvolutions.OriginalCalendarConcentrationLemma
