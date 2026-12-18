import MultiplicativeConvolutions.OriginalHaarUpperEntropyRate
import MultiplicativeConvolutions.HaarCalendarTailEvent
import MultiplicativeConvolutions.OriginalNestedDisplacementGrid
import MultiplicativeConvolutions.ActualConditionalDisplacementDeficit

/-! Mean conditional entropy for actual nested displacement grids
is exactly the Haar entropy increment. -/
noncomputable section
namespace MultiplicativeConvolutions.HaarNestedDisplacementEntropy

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

def originalNestedIncrement (t : ℝ) (M : ℕ) (q : State I×Flat V) : ℝ :=
  let Q := productPosterior (fun p : I×ℕ=>μ p.1) (fun p=>g p.1) q.2
  conditionalEntropy (joint Q (clockGridLabel P C B t q.1)
    (clockGridLabel P C B (t+Real.log M) q.1))

set_option maxHeartbeats 1000000 in
omit [∀ i,NeZero (m i)] in
include hB hδ hD hp hp1 hL in
theorem haar_nested_displacement_entropy_mean (t : ℝ) (M : ℕ) (hM : 0<M) :
    let Q := (normalized s p H).prod (calLaw μ g)
    (∫ q,originalNestedIncrement P C B μ g t M (physicalCalendarPair s q) ∂Q)=
      steadyEntropy P C B μ g s p H (t+Real.log M)-steadyEntropy P C B μ g s p H t := by
  intro Q
  let G := normalized s p H
  let F := physicalCalendarPair (V:=V) s
  let u := t+Real.log M
  haveI : IsProbabilityMeasure G :=
    normalized_probability s p (fun i j=>(hp i j).le) hp1 hδ hD hL H
  haveI : IsProbabilityMeasure Q := by unfold Q; infer_instance
  have hF : Measurable F := measurable_physicalCalendarPair s
  have he : (fun q=>originalNestedIncrement P C B μ g t M (F q)) =ᵐ[Q]
      (fun q=>calEntropy P C B μ g u (F q).1 (F q).2-calEntropy P C B μ g t (F q).1 (F q).2) := by
    have Hq := (Measure.quasiMeasurePreserving_fst (μ:=G) (ν:=calLaw μ g)).ae
      (normalized_carried_by_stateSpace s p (fun _=>L) hL H)
    filter_upwards [Hq] with q hq
    exact original_nested_displacement_entropy P C B μ g hB t M hM (F q).1
      (embedded_validSlope q.1.val) (fun i=>(stateSpace_delays s _ q.1 hq i).1) (F q).2
  rw [integral_congr_ae he]
  have hI (r : ℝ) : Integrable (fun q=>calEntropy P C B μ g r (F q).1 (F q).2) Q :=
    integrable_calendar_entropy P C B μ g Q r F hF
  rw [integral_sub (hI u) (hI t),integral_prod _ (hI u),integral_prod _ (hI t)]
  rfl

set_option maxHeartbeats 1800000 in
include hB hδ hE hde hs hD hs₀ hp hp1 hμ hL hMaps in
theorem haar_nested_displacement_entropy_upper (D : ℝ)
    (hRate : Tendsto (fun r : ℝ=>steadyEntropy P C B μ g s p H r/r) atTop (𝓝 D))
    (t : ℝ) (ht : 0≤t) (M : ℕ) (hM : 1≤M) :
    let Q := (normalized s p H).prod (calLaw μ g)
    (∫ q,originalNestedIncrement P C B μ g t M (physicalCalendarPair s q) ∂Q) ≤
      (Real.log M)*D + Real.log (5^(Fintype.card J):ℕ) := by
  dsimp only
  rw [haar_nested_displacement_entropy_mean P C B hB μ g hδ s hD p hp hp1 H hL t M (by omega)]
  exact original_haar_upper_entropy_increment P C B hB μ g e σ hδ hE s hde hs hD hs₀
    p hp hp1 hμ H hL b hMaps D hRate t (Real.log M) ht (Real.log_nonneg (by exact_mod_cast hM))

end MultiplicativeConvolutions.HaarNestedDisplacementEntropy
