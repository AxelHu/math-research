import MultiplicativeConvolutions.PhysicalGridInformationAverage

/-! The actual averaged entropy increment equals the original finite
stopped information up to the single bounded grid-shift cost. -/
noncomputable section
namespace MultiplicativeConvolutions.HaarOriginalInformationGap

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
open scoped Classical ENNReal BigOperators

theorem integral_gap {X : Type*} [MeasurableSpace X] (Q : Measure X) [IsProbabilityMeasure Q]
    (f g h : X→ℝ) (hf : Integrable f Q) (hg : Integrable g Q) (hh : Integrable h Q) (K : ℝ)
    (hGap : ∀ᵐ x ∂Q,|f x-g x-h x|≤K) :
    |(∫ x,f x ∂Q)-(∫ x,g x ∂Q)-(∫ x,h x ∂Q)|≤K := by
  have h₁ : (∫ x,f x-g x ∂Q)=(∫ x,f x ∂Q)-(∫ x,g x ∂Q) := integral_sub hf hg
  have h₂ : (∫ x,f x-g x-h x ∂Q)=(∫ x,f x-g x ∂Q)-(∫ x,h x ∂Q) :=
    integral_sub (hf.sub hg) hh
  rw [←h₁,←h₂]
  exact (abs_integral_le_integral_abs).trans <| (integral_mono_ae
    ((hf.sub hg).sub hh).abs (integrable_const K) hGap).trans_eq <|
      by simp only [integral_const,probReal_univ,one_smul]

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

set_option maxHeartbeats 1700000 in
omit [H.IsAddHaarMeasure] in
include hB hde hs hD hs₀ hMaps in
theorem averageEntropy_information_grid_gap (t u : ℝ) (ht : 0≤t) (c₀ : State I)
    (hc : validSlope c₀) (hDelay : physicalDelays c₀) :
    |averageEntropy P C B μ g (t+u) c₀-
      (∫ x,averageEntropy P C B μ g u (advance s hδ hD t c₀ x)
        ∂Measure.pi (fun i=>law (μ i)))-
      meanObs μ g (physicalGridInfo P C B μ g e hδ hE t (t+u)) c₀|≤
        Real.log (5^(Fintype.card J):ℕ) := by
  let next c := (nextCalState e σ hδ hE t c₀ c,rest (calCut e hδ hE t (fun i=>(c₀ i).1) c) c)
  let A c := calEntropy P C B μ g (t+u) c₀ c
  let T' c := calEntropy P C B μ g u (next c).1 (next c).2
  let G' c := physicalGridInfo P C B μ g e hδ hE t (t+u) (c₀,c)
  let K := Real.log (5^(Fintype.card J):ℕ)
  have hSlope : boundedSlope c₀ := by
    intro i
    rw [hc i,←Real.exp_zero,Real.exp_le_exp]
    exact neg_nonpos.mpr (hDelay i)
  have hNext : Measurable next := measurable_nextCalState_and_tail e σ hδ hE
    (fun _=>measurable_of_countable _) (fun _=>measurable_of_countable _) t c₀
  have hAI : Integrable A (calLaw μ g) :=
    integrable_calendar_entropy P C B μ g _ (t+u) (fun c=>(c₀,c)) (measurable_const.prodMk measurable_id)
  have hT'I : Integrable T' (calLaw μ g) := integrable_calendar_entropy P C B μ g _ u next hNext
  have hG'I : Integrable G' (calLaw μ g) := Integrable.of_bound
    ((measurable_physicalGridInfo P C B μ g e hδ hE t (t+u)).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable _
    (Eventually.of_forall fun c=>by
      have H' := physicalGridInfo_band P C B μ g e hδ hE t (t+u) (c₀,c)
      rw [Real.norm_of_nonneg H'.1]
      exact H'.2)
  have hT : (∫ c,T' c ∂calLaw μ g)=
      ∫ x,averageEntropy P C B μ g u (advance s hδ hD t c₀ x) ∂Measure.pi (fun i=>law (μ i)) :=
    average_revealed_tail P C B μ g s e σ hde hs hδ hD hE t u c₀
  have h := original_calendar_information_grid_gap P C B hB μ g b s hMaps e σ hde hs hs₀ hδ hD hE t u ht c₀ hc hDelay
  have h' : ∀ᵐ c ∂calLaw μ g, |A c-T' c-G' c|≤K := by
    simpa only [A,T',G',next,physicalGridInfo,if_pos (And.intro hDelay hSlope)] using h
  have he := integral_gap (calLaw μ g) A T' G' hAI hT'I hG'I K h'
  rw [hT] at he
  exact he

attribute [local irreducible] normalized
set_option maxHeartbeats 2600000 in
include hB hde hs hD hs₀ hp hp1 hμ hL hMaps in
theorem steadyEntropy_information_grid_gap (t u : ℝ) (ht : 0≤t) :
    |steadyEntropy P C B μ g s p H (t+u)-steadyEntropy P C B μ g s p H u-
      steadyGridInformation P C B μ g e hδ hE s p H t (t+u)|≤Real.log (5^(Fintype.card J):ℕ) := by
  let M := normalized s p H
  let W := fun _ : I=>L
  haveI : IsProbabilityMeasure M := normalized_probability s p hp hp1 hδ hD hL H
  let f : clockGroup s→ℝ := entropyAt P C B μ g s u
  let a : clockGroup s→ℝ := entropyAt P C B μ g s (t+u)
  let T : clockGroup s→ℝ := expectReal s hδ hD μ t f
  let G : clockGroup s→ℝ := gridInformationAt P C B μ g e hδ hE s t (t+u)
  let K := Real.log (5^(Fintype.card J):ℕ)
  have hF : Measurable f := measurable_entropyAt P C B μ g s u
  have hF0 (z : clockGroup s) : 0≤f z := (entropyAt_band P C B μ g s u z).1
  have hF1 (z : clockGroup s) : f z≤logGridSize J B u := (entropyAt_band P C B μ g s u z).2
  have hA' : Measurable (fun q : clockGroup s×Path m=>groupAdvance s hδ hD t q.1 q.2) :=
    (measurable_joint_groupAdvance s hs₀ hδ hD).comp
      (measurable_const.prodMk (measurable_fst.prodMk measurable_snd))
  have hTM : Measurable T := (hF.comp hA').stronglyMeasurable.integral_prod_right'.measurable
  have hSize : 0≤logGridSize J B u := by
    unfold logGridSize
    exact Real.log_natCast_nonneg _
  have hTB (v : clockGroup s) : ‖T v‖≤logGridSize J B u := by
    have h : 0≤T v ∧ T v≤logGridSize J B u :=
      expectReal_in_band s hδ hD μ hs₀ t f v hF hF0 hSize hF1
    rw [Real.norm_of_nonneg h.1]
    exact h.2
  have hTI : Integrable T M := Integrable.of_bound hTM.aestronglyMeasurable
    (logGridSize J B u) (Eventually.of_forall hTB)
  have hGM : Measurable G := gridInformationAt_measurable P C B μ g e hδ hE s t (t+u)
  have hGB (v : clockGroup s) : ‖G v‖≤wordBudget m δ t := by
    have h : 0≤G v ∧ G v≤wordBudget m δ t := gridInformationAt_band P C B μ g e hδ hE s t (t+u) v
    rw [Real.norm_of_nonneg h.1]
    exact h.2
  have hGI : Integrable G M := Integrable.of_bound hGM.aestronglyMeasurable
    (wordBudget m δ t) (Eventually.of_forall hGB)
  have hPt : ∀ᵐ v ∂M,|a v-T v-G v|≤K := by
    filter_upwards [normalized_carried_by_stateSpace s p W hL H] with v hv
    let c₀ := embedState v.val
    have hDelay : physicalDelays c₀ := fun i=>(stateSpace_delays s W v hv i).1
    have hPoint := averageEntropy_information_grid_gap P C B hB μ g e σ hδ hE s hde hs hD hs₀
      b hMaps t u ht c₀ (embedded_validSlope v.val) hDelay
    have hT : (∫ x,averageEntropy P C B μ g u (advance s hδ hD t c₀ x)
        ∂Measure.pi (fun i=>law (μ i)))=T v := by
      apply integral_congr_ae
      apply Eventually.of_forall
      intro x
      change averageEntropy P C B μ g u (advance s hδ hD t c₀ x)=
        averageEntropy P C B μ g u (embedState (groupAdvance s hδ hD t v x).val)
      rw [embed_groupAdvance s hs₀ hδ hD]
    rw [hT] at hPoint
    exact hPoint
  have he := integral_gap M a T G (entropyAt_integrable P C B μ g s p H (t+u)) hTI hGI K hPt
  have hStat : (∫ v,T v ∂M)=steadyEntropy P C B μ g s p H u :=
    expectReal_stationary s hδ hD μ hs₀ p hp hp1 hμ t ht H f hF hF0 (logGridSize J B u) hF1
  rw [hStat] at he
  exact he

end MultiplicativeConvolutions.HaarOriginalInformationGap
