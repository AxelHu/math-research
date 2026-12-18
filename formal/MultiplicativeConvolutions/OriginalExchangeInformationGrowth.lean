import MultiplicativeConvolutions.HaarShiftedPrefixInformation
import MultiplicativeConvolutions.OriginalHaarUpperEntropyRate
import MultiplicativeConvolutions.CompactFamilyOriginalEntropyLower
import MultiplicativeConvolutions.ExchangeGrowthFromRates
import MultiplicativeConvolutions.ShiftedActualCalendarInformation
import MultiplicativeConvolutions.HaarOriginalInformationGap
import MultiplicativeConvolutions.PhysicalGridInformationAverage

/-! The actual averaged entropy increment equals the original finite
stopped information up to the single bounded grid-shift cost. -/
noncomputable section
namespace MultiplicativeConvolutions.OriginalExchangeInformationGrowth

open Filter MeasureTheory Set ProbabilityTheory Topology
open MultiplicativeConvolutions.DependentStoppedCalendarLaw
open MultiplicativeConvolutions.DependentCalendarActualCut
open MultiplicativeConvolutions.ActualAffineCalendarCoding
open MultiplicativeConvolutions.ActualClockRescaling
open MultiplicativeConvolutions.ActualRenewalState
open MultiplicativeConvolutions.ActualFreshCalendarAverage
open MultiplicativeConvolutions.AveragedOriginalClockEntropy
open MultiplicativeConvolutions.OriginalClockBlockEntropy
open MultiplicativeConvolutions.HaarStationaryEntropyRate
open MultiplicativeConvolutions.SignedClockGroup
open MultiplicativeConvolutions.ClockHaarDensity
open MultiplicativeConvolutions.CompactClockStateSpace
open MultiplicativeConvolutions.InvariantCompactClockState
open MultiplicativeConvolutions.AveragedClockCoupling
open MultiplicativeConvolutions.RealClockMarkovAverages
open MultiplicativeConvolutions.CompactSubsystemCoding
open MultiplicativeConvolutions.ClockMatrixObservations
open MultiplicativeConvolutions.OriginalClockObservableMeans
open MultiplicativeConvolutions.CalendarInformationBounds
open MultiplicativeConvolutions.CalendarExactInformationMeasurable
open MultiplicativeConvolutions.ActualCalendarInformationComparison
open MultiplicativeConvolutions.HaarExactCalendarInformation
open MultiplicativeConvolutions.PhysicalGridInformationAverage
open MultiplicativeConvolutions.BernoulliPrefixLaw
open MultiplicativeConvolutions.JointClockMeasurability
open MultiplicativeConvolutions.HaarOriginalInformationGap
open MultiplicativeConvolutions.ShiftedActualCalendarInformation
open MultiplicativeConvolutions.HaarShiftedPrefixInformation
open MultiplicativeConvolutions.OriginalHaarUpperEntropyRate
open MultiplicativeConvolutions.CompactFamilyOriginalEntropyLower
open MultiplicativeConvolutions.OriginalEntropyUniformLower
open MultiplicativeConvolutions.ExchangeGrowthFromRates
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



variable (maxLetter : ∀ i,Fin (m i))
  (hMax : ∀ i j,clockDuration (s i) j≤clockDuration (s i) (maxLetter i))

set_option maxHeartbeats 1700000 in
include hB hδ hE hde hs hD hs₀ hp hp1 hμ hL hMaps hMax in
theorem original_haar_lower_increment_for_rate
    (D : Budget (J:=J) C B→ℝ)
    (hLimit : ∀ R,Tendsto (fun n : ℕ=>steadyEntropy R.val C B μ g s p H n/(n:ℝ)) atTop (𝓝 (D R)))
    (u : ℝ) (hu : u<D ⟨P,hB⟩) :
    ∃ M : ℝ,0≤M ∧ ∀ t r : ℝ,0≤t→0≤r→
      u*r-M≤steadyEntropy P C B μ g s p H (t+r)-steadyEntropy P C B μ g s p H t := by
  let R₀ : Budget (J:=J) C B := ⟨P,hB⟩
  let K : Set (Budget (J:=J) C B) := {R₀}
  have hK : IsCompact K := isCompact_singleton
  have hD₀ (R : Budget (J:=J) C B) (hR : R∈K) : u<D R := by
    have he : R=R₀ := hR
    rw [he]
    exact hu
  obtain ⟨N,hLw⟩ := uniform_lower_increment_original_compact C B μ g s hs₀ e σ hde hs hδ hD hE b hMaps
    maxLetter hMax p hp hp1 hμ H hL D hLimit K hK u hD₀
  let Q := normalized s p H
  haveI : IsProbabilityMeasure Q := normalized_probability s p (fun i j=>(hp i j).le) hp1 hδ hD hL H
  let W i := clockDuration (s i) (maxLetter i)
  refine ⟨max N 0,le_max_right _ _,?_⟩
  intro t r ht hr
  let A (k : ℝ) (v : clockGroup s) := entropyAt P C B μ g s k v
  have hSpec : ∀ᵐ v ∂Q,u*r-max N 0≤A (t+r) v-A t v := by
    filter_upwards [normalized_carried_by_stateSpace s p W hMax H] with v hv
    have hM := hLw R₀ (by simp [K]) (⟨v,hv⟩ : admissible s maxLetter) t r ht hr
    exact (sub_le_sub_left (le_max_left _ _) _).trans hM
  have hA (k : ℝ) : Integrable (A k) Q := entropyAt_integrable P C B μ g s p H k
  have hInt := integral_mono_ae (integrable_const (u*r-max N 0)) ((hA (t+r)).sub (hA t)) hSpec
  change (∫ _ : clockGroup s,u*r-max N 0 ∂Q)≤(∫ v,A (t+r) v-A t v ∂Q) at hInt
  rw [integral_sub (hA (t+r)) (hA t),integral_const,probReal_univ,one_smul] at hInt
  exact hInt

set_option maxHeartbeats 1100000 in
include hB hδ hE hde hs hD hs₀ hp hp1 hμ hL hMaps hMax in
theorem original_shifted_exchange_window_growth
    (D : Budget (J:=J) C B→ℝ)
    (hLimit : ∀ R,Tendsto (fun n : ℕ=>steadyEntropy R.val C B μ g s p H n/(n:ℝ)) atTop (𝓝 (D R)))
    (hRate : Tendsto (fun r : ℝ=>steadyEntropy P C B μ g s p H r/r) atTop (𝓝 (D ⟨P,hB⟩)))
    (ε : ℝ) (hε : 0<ε) :
    ∃ T₀>0,∀ T≥T₀,∀ (v : J→ℝ), (∀ j,|v j|≤1) → ∀ k t₁ t₂,0≤k→T≤t₁→t₁≤t₂→t₂≤3*T→
      steadyShiftedGridInfo P C B μ g e hδ hE s p H k (k+t₂) v-
        steadyShiftedGridInfo P C B μ g e hδ hE s p H k (k+t₁) v≤ε*T := by
  let S := {v : J→ℝ // ∀ j,|v j|≤1}
  let A := steadyEntropy P C B μ g s p H
  let I₀ (v : S) (k t : ℝ) := steadyShiftedGridInfo P C B μ g e hδ hE s p H k (k+t) v.val
  let L₀ := Real.log (5^(Fintype.card J):ℕ)
  have hL₀ : 0≤L₀ := Real.log_natCast_nonneg _
  let D₀ := D ⟨P,hB⟩
  have hC (v : S) (k t : ℝ) (hk : 0≤k) (_ht : 0≤t) : |A (k+t)-A t-I₀ v k t|≤3*L₀ :=
    steady_shifted_prefix_entropy_gap P C B hB μ g e σ hδ hE s hde hs hD hs₀ p (fun i j=>(hp i j).le)
      hp1 hμ H hL b hMaps k t hk v.val v.property
  have hU (t r : ℝ) (ht : 0≤t) (hr : 0≤r) : A (t+r)-A t≤D₀*r+L₀ := by
    rw [mul_comm D₀ r]
    exact original_haar_upper_entropy_increment P C B hB μ g e σ hδ hE s hde hs hD hs₀ p hp hp1 hμ H hL b hMaps D₀ hRate t r ht hr
  have hLo (η : ℝ) (hη : 0<η) : ∃ N : ℝ,0≤N ∧ ∀ t r,0≤t→0≤r→(D₀-η)*r-N≤A (t+r)-A t :=
    original_haar_lower_increment_for_rate P C B hB μ g e σ hδ hE s hde hs hD hs₀ p hp hp1 hμ H hL b hMaps
      maxLetter hMax D hLimit (D₀-η) (sub_lt_self _ hη)
  obtain ⟨T₀,hT₀,hWin⟩ := window_information_growth A I₀ D₀ (3*L₀) L₀
    (mul_nonneg (by norm_num) hL₀) hL₀ hC hU hLo ε hε
  exact ⟨T₀,hT₀,fun T hT v hv=>hWin T hT (⟨v,hv⟩ : S)⟩

end MultiplicativeConvolutions.OriginalExchangeInformationGrowth
