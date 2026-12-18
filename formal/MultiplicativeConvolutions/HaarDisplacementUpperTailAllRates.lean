import MultiplicativeConvolutions.HaarDisplacementUpperTail
import MultiplicativeConvolutions.DisplacementUpperTailAllRates
/-! Mean conditional entropy for actual nested displacement grids
is exactly the Haar entropy increment. -/
noncomputable section
namespace MultiplicativeConvolutions.HaarDisplacementUpperTailAllRates

open Set Filter MeasureTheory ProbabilityTheory Topology
open MultiplicativeConvolutions.DependentStoppedCalendarLaw
open MultiplicativeConvolutions.ActualClockRescaling
open MultiplicativeConvolutions.ActualRenewalState
open MultiplicativeConvolutions.AveragedOriginalClockEntropy
open MultiplicativeConvolutions.HaarStationaryEntropyRate
open MultiplicativeConvolutions.SignedClockGroup
open MultiplicativeConvolutions.ClockHaarDensity
open MultiplicativeConvolutions.CompactSubsystemCoding
open MultiplicativeConvolutions.ClockMatrixObservations
open MultiplicativeConvolutions.HaarExactCalendarInformation
open MultiplicativeConvolutions.PhysicalGridInformationAverage
open MultiplicativeConvolutions.HaarOriginalInformationGap
open MultiplicativeConvolutions.DyadicLatticeEntropyUpper
open scoped Classical ENNReal BigOperators

variable {I J : Type*} [Fintype I] [Fintype J] {m : I→ℕ} {V : I→Type*} {E : I→Set ℝ}
  [∀ i,MeasurableSpace (V i)] [∀ i,MeasurableSingletonClass (V i)] [∀ i,Fintype (V i)]
  [∀ i,NeZero (m i)]
  (P : J→I→ℝ) (C : ∀ i,CodingData (E i) (m i)) (B : ℕ) (hB : ∀ j,diameterBudget P C j≤B)
  (μ : ∀ i,Measure (Fin (m i))) [∀ i,IsProbabilityMeasure (μ i)] (g : ∀ i,Fin (m i)→V i)
  (e σ : ∀ i,V i→ℝ) {δ : ℝ} (hδ : 0<δ) (hE : ∀ i l,δ≤e i l)
  (s : ∀ i,Fin (m i)→ℝ) (hde : ∀ i j,clockDuration (s i) j=e i (g i j))
  (hs : ∀ i j,s i j=σ i (g i j)) (hD : ∀ i j,δ≤clockDuration (s i) j)
  (hs₀ : ∀ i j,0 < |s i j|)
  (p : ∀ i,Fin (m i)→ℝ) (hp : ∀ i j,0<p i j) (hp1 : ∀ i,∑ j,p i j=1)
  (hμ : ∀ i j,μ i {j}=ENNReal.ofReal (p i j))
  (H : Measure (clockGroup s)) [H.IsAddHaarMeasure]
  {L : ℝ} (hL : ∀ i j,clockDuration (s i) j≤L)
  (b : ∀ i,Fin (m i)→ℝ) (hMaps : ∀ i j z,((C i).S j).map z=b i j+s i j*z)


open MultiplicativeConvolutions.FiniteGridObservationEntropy
open MultiplicativeConvolutions.FiniteEntropyConditioning
open MultiplicativeConvolutions.ActualObservationChain
open MultiplicativeConvolutions.CompactClockStateSpace
open MultiplicativeConvolutions.InvariantCompactClockState
open MultiplicativeConvolutions.ActualAffineCalendarCoding
open MultiplicativeConvolutions.DependentStoppedCalendarLaw
open MultiplicativeConvolutions.IndependentCalendarPosterior
open MultiplicativeConvolutions.OriginalClockBlockEntropy
open MultiplicativeConvolutions.HaarCalendarTailEvent
open MultiplicativeConvolutions.OriginalProjectedConditionalGrid
open MultiplicativeConvolutions.OriginalNestedDisplacementGrid
open MultiplicativeConvolutions.OriginalHaarUpperEntropyRate


open MultiplicativeConvolutions.HaarNestedDisplacementEntropy
open MultiplicativeConvolutions.DisplacementThresholds
open MultiplicativeConvolutions.FiniteEntropyChain
open MultiplicativeConvolutions.FiniteEntropyComparison
open MultiplicativeConvolutions.ConditionalGridEntropy
open MultiplicativeConvolutions.ActualConditionalDisplacementDeficit


open MultiplicativeConvolutions.HaarDisplacementUpperTail
open MultiplicativeConvolutions.DisplacementUpperTailAllRates

set_option maxHeartbeats 1600000 in
include hB hδ hE hde hs hD hs₀ hp hp1 hμ hL hMaps in
theorem haar_displacement_upper_tail_all_rates (D : ℝ)
    (hRate : Tendsto (fun r : ℝ=>steadyEntropy P C B μ g s p H r/r) atTop (𝓝 D))
    (t : ℝ) (ht : 0≤t) (M : ℕ) (hM : 1<M)
    (γ ρ A ε : ℝ) (hD₀ : 0≤D) (hγ : 0≤γ) (hρ : 0<ρ) (hA : 0≤A) (hε : 0≤ε)
    (G : Set (clockGroup s×Flat V)) (hG : MeasurableSet G)
    (hExc : ((normalized s p H).prod (calLaw μ g)).real Gᶜ≤ε)
    (hLow : ∀ q∈G,(D-γ)*Real.log M-A≤originalNestedIncrement P C B μ g t M (physicalCalendarPair s q)) :
    let Q := (normalized s p H).prod (calLaw μ g)
    let F := fun q=>originalNestedIncrement P C B μ g t M (physicalCalendarPair s q)
    Q.real {q | (D+ρ/4)*Real.log M≤F q}≤
      ε+(4/ρ)*(γ+(A+Real.log (5^(Fintype.card J):ℕ))/Real.log M+D*ε) := by
  intro Q F
  haveI : IsProbabilityMeasure (normalized s p H) :=
    normalized_probability s p (fun i j=>(hp i j).le) hp1 hδ hD hL H
  haveI : IsProbabilityMeasure Q := by unfold Q; infer_instance
  have hF : Measurable F := (measurable_originalNestedIncrement P C B μ g t M).comp
    (measurable_physicalCalendarPair s)
  have hPos (q : clockGroup s×Flat V) : 0≤F q :=
    (originalNestedIncrement_band P C B μ g t M _).1
  have hI : Integrable F Q := ((integrable_const (logGridSize J B (t+Real.log M))).mono'
    hF.aestronglyMeasurable (Eventually.of_forall fun q=>by
      rw [Real.norm_of_nonneg (hPos q)]
      exact (originalNestedIncrement_band P C B μ g t M _).2))
  have hb : 0<Real.log (M:ℝ) := Real.log_pos (by exact_mod_cast hM)
  have hMean : (∫ q,F q ∂Q)≤D*Real.log M+Real.log (5^(Fintype.card J):ℕ) :=
    (haar_nested_displacement_entropy_upper P C B hB μ g e σ hδ hE s hde hs hD hs₀
      p hp hp1 hμ H hL b hMaps D hRate t ht M hM.le).trans_eq (by rw [mul_comm (Real.log (M:ℝ)) D])
  exact displacement_upper_log_tail_all_rates Q F hF hI hPos G hG D γ ρ (Real.log M) A
    (Real.log (5^(Fintype.card J):ℕ)) ε hD₀ hγ hρ hb hA (Real.log_natCast_nonneg _) hε
    hLow hMean hExc

end MultiplicativeConvolutions.HaarDisplacementUpperTailAllRates
