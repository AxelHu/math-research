import MultiplicativeConvolutions.ShiftedActualCalendarInformation
import MultiplicativeConvolutions.HaarOriginalInformationGap
import MultiplicativeConvolutions.PhysicalGridInformationAverage

/-! The actual averaged entropy increment equals the original finite
stopped information up to the single bounded grid-shift cost. -/
noncomputable section
namespace MultiplicativeConvolutions.HaarShiftedPrefixInformation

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
  (p : ∀ i,Fin (m i)→ℝ) (hp : ∀ i j,0≤p i j) (hp1 : ∀ i,∑ j,p i j=1)
  (hμ : ∀ i j,μ i {j}=ENNReal.ofReal (p i j))
  (H : Measure (clockGroup s)) [H.IsAddHaarMeasure]
  {L : ℝ} (hL : ∀ i j,clockDuration (s i) j≤L)
  (b : ∀ i,Fin (m i)→ℝ) (hMaps : ∀ i j z,((C i).S j).map z=b i j+s i j*z)


def physicalShiftedInfo (t r : ℝ) (v : J→ℝ) (z : State I×Flat V) : ℝ :=
  if physicalDelays z.1 ∧ boundedSlope z.1 then shiftedCalInfo P C B μ g e hδ hE t r v z.1 z.2 else 0

omit [∀ i,NeZero (m i)] in
theorem measurable_physicalShiftedInfo (t r : ℝ) (v : J→ℝ) :
    Measurable (physicalShiftedInfo P C B μ g e hδ hE t r v) :=
  Measurable.ite (measurable_fst (measurableSet_physicalDelays.inter measurableSet_boundedSlope))
    (measurable_shiftedCalInfo P C B μ g e hδ hE t r v) measurable_const

omit [∀ i,NeZero (m i)] in
include hB in
theorem physical_shifted_info_gap (t r : ℝ) (v : J→ℝ) (hv : ∀ j,|v j|≤1) (z : State I×Flat V) :
    |physicalShiftedInfo P C B μ g e hδ hE t r v z-physicalGridInfo P C B μ g e hδ hE t r z|≤
      2*Real.log (5^(Fintype.card J):ℕ) := by
  by_cases hz : physicalDelays z.1 ∧ boundedSlope z.1
  · simpa only [physicalShiftedInfo,physicalGridInfo,if_pos hz] using
      shiftedCalInfo_close P C B μ g e hδ hE hB t r v hv z.1 hz.2 z.2
  · simp only [physicalShiftedInfo,physicalGridInfo,if_neg hz,sub_self,abs_zero]
    exact mul_nonneg (by norm_num) (Real.log_natCast_nonneg _)

def steadyShiftedGridInfo (t r : ℝ) (v : J→ℝ) : ℝ :=
  ∫ q,meanObs μ g (physicalShiftedInfo P C B μ g e hδ hE t r v) (embedState q.val) ∂normalized s p H

set_option maxHeartbeats 1300000 in
omit [∀ i,NeZero (m i)] in
include hB hp hp1 hδ hD hL in
theorem steady_shifted_grid_info_close (t r : ℝ) (v : J→ℝ) (hv : ∀ j,|v j|≤1) :
    |steadyShiftedGridInfo P C B μ g e hδ hE s p H t r v-
      steadyGridInformation P C B μ g e hδ hE s p H t r|≤2*Real.log (5^(Fintype.card J):ℕ) := by
  let Q := normalized s p H
  haveI : IsProbabilityMeasure Q := normalized_probability s p hp hp1 hδ hD hL H
  let f := physicalShiftedInfo P C B μ g e hδ hE t r v
  let g₀ := physicalGridInfo P C B μ g e hδ hE t r
  let U := 2*Real.log (5^(Fintype.card J):ℕ)
  have hU : 0≤U := mul_nonneg (by norm_num) (Real.log_natCast_nonneg _)
  have hClose (z : State I×Flat V) : |f z-g₀ z|≤U :=
    physical_shifted_info_gap P C B hB μ g e hδ hE t r v hv z
  have hFM : Measurable f := measurable_physicalShiftedInfo P C B μ g e hδ hE t r v
  have hGM : Measurable g₀ := measurable_physicalGridInfo P C B μ g e hδ hE t r
  let W := wordBudget m δ t
  have hGB (z : State I×Flat V) : |g₀ z|≤W := by
    have H := physicalGridInfo_band P C B μ g e hδ hE t r z
    rw [abs_of_nonneg H.1]
    exact H.2
  have hFB (z : State I×Flat V) : |f z|≤W+U := by
    have H := abs_add_le (f z-g₀ z) (g₀ z)
    rw [sub_add_cancel] at H
    exact H.trans (by linarith only [hClose z,hGB z])
  let F (z : clockGroup s) := meanObs μ g f (embedState z.val)
  let G (z : clockGroup s) := meanObs μ g g₀ (embedState z.val)
  have hF_M : Measurable F := (measurable_meanObs μ g f hFM).comp
    (measurable_physical_embed.comp measurable_subtype_coe)
  have hG_M : Measurable G := gridInformationAt_measurable P C B μ g e hδ hE s t r
  have hG_B (z : clockGroup s) : |G z|≤W := by
    have H := gridInformationAt_band P C B μ g e hδ hE s t r z
    change 0≤G z ∧ G z≤W at H
    rw [abs_of_nonneg H.1]
    exact H.2
  have hFG (z : clockGroup s) : |F z-G z|≤U := by
    let z₀ := embedState z.val
    have hFz : Integrable (fun cal=>f (z₀,cal)) (calLaw μ g) :=
      Integrable.of_bound (hFM.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable (W+U)
        (Eventually.of_forall (fun cal=>by rw [Real.norm_eq_abs]; exact hFB (z₀,cal)))
    have hGz : Integrable (fun cal=>g₀ (z₀,cal)) (calLaw μ g) :=
      Integrable.of_bound (hGM.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable W
        (Eventually.of_forall (fun cal=>by rw [Real.norm_eq_abs]; exact hGB (z₀,cal)))
    have h := integral_gap (calLaw μ g) (fun cal=>f (z₀,cal)) (fun cal=>g₀ (z₀,cal)) (fun _=>0)
      hFz hGz (integrable_const 0) U (Eventually.of_forall fun cal=>by simpa only [sub_zero] using hClose (z₀,cal))
    simpa only [integral_zero,sub_zero,meanObs,F,G,z₀] using h
  have hFI : Integrable F Q := Integrable.of_bound hF_M.aestronglyMeasurable (W+U) (Eventually.of_forall fun z=>by
    rw [Real.norm_eq_abs]
    have H := abs_add_le (F z-G z) (G z)
    rw [sub_add_cancel] at H
    exact H.trans (by linarith only [hFG z,hG_B z]))
  have hGI : Integrable G Q := Integrable.of_bound hG_M.aestronglyMeasurable W (Eventually.of_forall fun z=>by
    rw [Real.norm_eq_abs]; exact hG_B z)
  have H₀ := integral_gap Q F G (fun _=>0) hFI hGI (integrable_const 0) U
    (Eventually.of_forall fun z=>by simpa only [sub_zero] using hFG z)
  simpa only [integral_zero,sub_zero,steadyShiftedGridInfo,steadyGridInformation,F,G,Q] using H₀

set_option maxHeartbeats 950000 in
include hB hp hp1 hμ hδ hD hL hde hs hs₀ hMaps in
theorem steady_shifted_prefix_entropy_gap (t u : ℝ) (ht : 0≤t) (v : J→ℝ) (hv : ∀ j,|v j|≤1) :
    |steadyEntropy P C B μ g s p H (t+u)-steadyEntropy P C B μ g s p H u-
      steadyShiftedGridInfo P C B μ g e hδ hE s p H t (t+u) v|≤
      3*Real.log (5^(Fintype.card J):ℕ) := by
  have h₁ := steadyEntropy_information_grid_gap P C B hB μ g e σ hδ hE s hde hs hD hs₀ p hp hp1 hμ H hL b hMaps t u ht
  have h₂ := steady_shifted_grid_info_close P C B hB μ g e hδ hE s hD p hp hp1 H hL t (t+u) v hv
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp h₁).1,(abs_le.mp h₂).2],
    by linarith only [(abs_le.mp h₁).2,(abs_le.mp h₂).1]⟩

end MultiplicativeConvolutions.HaarShiftedPrefixInformation
