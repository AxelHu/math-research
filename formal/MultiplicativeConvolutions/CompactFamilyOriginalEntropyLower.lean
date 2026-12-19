import MultiplicativeConvolutions.OriginalEntropyUniformLower
import MultiplicativeConvolutions.ShiftSmoothedStationaryEntropy
import MultiplicativeConvolutions.UniformLowerCompactFamily

/-! The actual clock lower entropy estimate is uniform over compact
families of observations. Around each observation the SAME continuous
minorant works, so its original-clock Cesaro time is uniform there.
A finite subcover makes the offset error uniform over the whole family. -/
noncomputable section
namespace MultiplicativeConvolutions.CompactFamilyOriginalEntropyLower

open Filter MeasureTheory Set Topology ProbabilityTheory
open MultiplicativeConvolutions.ActualClockRescaling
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

abbrev Budget := {P : J→I→ℝ // ∀ j,diameterBudget P C j≤B}

def blockMinorant (j : ℝ) (P : Budget (J:=J) C B) (v : admissible s maxLetter) : ℝ :=
  smoothedMean C μ g (fun _ : J=>unitShift) (radius B j+1) j (P.val,embedState v.val.val)
    -shiftCost J-blockCost J B

omit [∀ i,NeZero (m i)] in
theorem continuous_blockMinorant (j : ℝ) :
    Continuous (fun q : Budget (J:=J) C B×admissible s maxLetter=>
      blockMinorant C B μ g s maxLetter j q.1 q.2) := by
  have hP : Continuous (fun q : Budget (J:=J) C B×admissible s maxLetter=>q.1.val) :=
    continuous_subtype_val.comp continuous_fst
  have hV : Continuous (fun q : Budget (J:=J) C B×admissible s maxLetter=>embedState q.2.val.val) :=
    continuous_physical_embed.comp (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))
  exact (((continuous_smoothedMean C μ g (fun _ : J=>unitShift) (radius B j+1) j).comp
    (hP.prodMk hV)).sub continuous_const).sub continuous_const

omit [∀ i,NeZero (m i)] in
theorem blockMinorant_below (j : ℝ) (P : Budget (J:=J) C B) (v : admissible s maxLetter) :
    blockMinorant C B μ g s maxLetter j P v≤entropyAt P.val C B μ g s j v.val-blockCost J B := by
  have h₀ (i : I) : |(embedState v.val.val i).2|≤1 := by
    rw [embedded_validSlope v.val.val i,←Real.exp_zero,Real.exp_le_exp]
    exact neg_nonpos.mpr (stateSpace_delays s _ v.val v.property i).1
  have h := mean_shift_error C μ g (fun _ : J=>unitShift) B j (P.val,embedState v.val.val)
    P.property h₀ unitShift_ae_abs_le_one
  unfold blockMinorant entropyAt
  linarith only [(abs_le.mp h).2]

set_option maxHeartbeats 1600000 in
include hs₀ hδ hD hMax hde hs hE hMaps hp hp1 hμ hW in
theorem uniform_rate_original_compact
    (D : Budget (J:=J) C B→ℝ)
    (hLimit : ∀ P,Tendsto (fun n : ℕ=>steadyEntropy P.val C B μ g s p H n/(n:ℝ)) atTop (𝓝 (D P)))
    (K : Set (Budget (J:=J) C B)) (hK : IsCompact K) (u : ℝ) (hu : 0≤u) (hD₀ : ∀ P∈K,u<D P) :
    ∃ M : ℝ,0≤M ∧ ∀ P∈K,∀ v : admissible s maxLetter,∀ r : ℝ,0≤r→
      u*r-M≤entropyAt P.val C B μ g s r v.val := by
  let S := admissible s maxLetter
  let Q := normalized s p H
  haveI : IsProbabilityMeasure Q := normalized_probability s p (fun i j=>(hp i j).le) hp1 hδ hD hW H
  haveI : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_stateSpace s _)
  let A (P : Budget (J:=J) C B) (M : ℝ) := ∀ v : S,∀ r : ℝ,0≤r→
    u*r-M≤entropyAt P.val C B μ g s r v.val
  change ∃ M : ℝ,0≤M ∧ ∀ P∈K,A P M
  apply compact_uniform_constant hK A
  · intro P a b hab h v r hr
    exact (sub_le_sub_left hab _).trans (h v r hr)
  · intro P₀ hP₀
    let G (n : ℕ) (P : Budget (J:=J) C B) := steadyEntropy P.val C B μ g s p H n
    let F (n : ℕ) (P : Budget (J:=J) C B) := smoothedSteady C μ g s p H (radius B n+1) n P.val
    have hClose (n : ℕ) (P : Budget (J:=J) C B) : |F n P-G n P|≤shiftCost J :=
      smoothedSteady_error C μ g s p H W hW P.val B P.property n
    obtain ⟨n,hn,hMargin⟩ :=
      continuous_minorant_witness G F D (blockCost J B) (shiftCost J) hLimit hClose P₀ (hD₀ P₀ hP₀)
    let j := (n:ℝ)
    have hj : 0<j := by
      change 0<(n:ℝ)
      exact_mod_cast hn
    let Φ (P : Budget (J:=J) C B) (v : S) := blockMinorant C B μ g s maxLetter j P v
    have hCM : Continuous (fun q : Budget (J:=J) C B×S=>Φ q.1 q.2) := continuous_blockMinorant C B μ g s maxLetter j
    let L₀ := F n P₀-blockCost J B-shiftCost J
    have hMe : j*u<L₀ := by
      have h := (lt_div_iff₀ hj).mp hMargin
      simpa only [mul_comm u j] using h
    let ε := (L₀-j*u)/2
    have hε : 0<ε := by dsimp [ε]; linarith only [hMe]
    let U : C(S,ℝ) := ⟨fun v=>Φ P₀ v-ε,(hCM.comp (continuous_const.prodMk continuous_id)).sub continuous_const⟩
    let f : S→ᵇ ℝ := BoundedContinuousFunction.mkOfCompact U
    have hPhiNear : ∀ᶠ P in 𝓝 P₀,∀ v : S,|Φ P v-Φ P₀ v|<ε := by
      have h := compact_state_continuous_perturbation (fun q : Budget (J:=J) C B×S=>Φ q.1 q.2)
        hCM P₀ (K:=Set.univ) isCompact_univ hε
      exact h.mono (fun _ hx v=>hx v (mem_univ v))
    have hFI : (∫ v,liftObservable S f v ∂Q)=L₀-ε := by
      let G₀ (v : clockGroup s) := smoothedMean C μ g (fun _ : J=>unitShift) (radius B j+1) j
        (P₀.val,embedState v.val)
      have hG₀ : Integrable G₀ Q :=
        Integrable.of_bound ((measurable_smoothedMean C μ g (J:=J) _ _).comp
          (measurable_const.prodMk (measurable_physical_embed.comp measurable_subtype_coe))).aestronglyMeasurable _
          (Eventually.of_forall fun v=>by
            have h := smoothMean_band C μ g (radius B j+1) j (P₀.val,embedState v.val)
            rw [Real.norm_of_nonneg h.1]
            exact h.2)
      calc
        _ = ∫ v,G₀ v-shiftCost J-blockCost J B-ε ∂Q := by
          apply integral_congr_ae
          filter_upwards [normalized_carried_by_stateSpace s p _ hMax H] with v hv
          rw [liftObservable,dif_pos hv]
          rfl
        _ = _ := by
          have h₁ := integral_sub hG₀ (integrable_const (shiftCost J))
          have h₂ := integral_sub (hG₀.sub (integrable_const (shiftCost J))) (integrable_const (blockCost J B))
          have h₃ := integral_sub ((hG₀.sub (integrable_const (shiftCost J))).sub (integrable_const (blockCost J B)))
            (integrable_const ε)
          change (∫ v, G₀ v-shiftCost J ∂Q) = _ at h₁
          change (∫ v, G₀ v-shiftCost J-blockCost J B ∂Q) =
            (∫ v,G₀ v-shiftCost J ∂Q) - _ at h₂
          change (∫ v, G₀ v-shiftCost J-blockCost J B-ε ∂Q) =
            (∫ v,G₀ v-shiftCost J-blockCost J B ∂Q) - _ at h₃
          rw [h₃,h₂,h₁]
          simp only [integral_const,probReal_univ,one_smul]
          change F n P₀-shiftCost J-blockCost J B-ε=_
          unfold L₀
          ring
    have hMeF : j*u<∫ v,liftObservable S f v ∂normalized s p H := by
      rw [hFI]
      dsimp only [ε]
      linarith only [hMe]
    obtain ⟨R,hR⟩ := time_average_lower_from_minorant s hs₀ hδ hD μ maxLetter hMax p hp hp1 hμ H hW j u f hMeF
    refine ⟨u*(max R 0+2*j)+max (blockCost J B) 0,?_⟩
    filter_upwards [hPhiNear] with P hNear
    have hf (v : S) : f v ≤ entropyAt P.val C B μ g s j v.val-blockCost J B := by
      change Φ P₀ v-ε≤_
      have h := blockMinorant_below C B μ g s maxLetter j P v
      have h' := (abs_lt.mp (hNear v)).1
      change Φ P v≤_ at h
      linarith only [h,h']
    exact fun v r hr=>lower_rate_with_given_time_average s hs₀ hδ hD μ maxLetter hMax
      P.val C B g e σ hde hs hE P.property b hMaps j hj u hu f hf R hR v r hr

set_option maxHeartbeats 1800000 in
include hs₀ hδ hD hMax hde hs hE hMaps hp hp1 hμ hW in
theorem uniform_lower_increment_original_compact
    (D : Budget (J:=J) C B→ℝ)
    (hLimit : ∀ P,Tendsto (fun n : ℕ=>steadyEntropy P.val C B μ g s p H n/(n:ℝ)) atTop (𝓝 (D P)))
    (K : Set (Budget (J:=J) C B)) (hK : IsCompact K) (u : ℝ) (hD₀ : ∀ P∈K,u<D P) :
    ∃ M : ℝ,∀ P∈K,∀ v : admissible s maxLetter,∀ t r : ℝ,0≤t→0≤r→
      u*r-M≤entropyAt P.val C B μ g s (t+r) v.val-entropyAt P.val C B μ g s t v.val := by
  let A (P : Budget (J:=J) C B) (r : ℝ) := entropyAt P.val C B μ g s r
  have hEmp (P : Budget (J:=J) C B) (v : admissible s maxLetter) (t r L : ℝ) (ht : 0≤t)
      (hR : ∀ w : admissible s maxLetter, L≤A P r w.val) :
      L≤expectReal s hδ hD μ t (A P r) v.val := by
    let ν := Measure.pi (fun i=>law (μ i))
    let G x := groupAdvance s hδ hD t v.val x
    have hm : Measurable G := (measurable_joint_groupAdvance s hs₀ hδ hD).comp
      (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    have hAi : Integrable (fun x : Path m=>A P r (G x)) ν :=
      Integrable.of_bound ((measurable_entropyAt P.val C B μ g s r).comp hm).aestronglyMeasurable _
        (Eventually.of_forall fun x=>by
          rw [Real.norm_of_nonneg (entropyAt_band P.val C B μ g s r (G x)).1]
          exact (entropyAt_band P.val C B μ g s r (G x)).2)
    have h := integral_mono (integrable_const L) hAi (fun x=>by
      have hG : G x∈admissible s maxLetter :=
        groupAdvance_preserves_stateSpace s hs₀ hδ hD _ hMax v.val v.property x ht
      exact hR ⟨G x,hG⟩)
    rw [integral_const,probReal_univ,one_smul] at h
    exact h
  by_cases hu : 0≤u
  · obtain ⟨M,_,hM⟩ := uniform_rate_original_compact C B μ g s hs₀ e σ hde hs hδ hD hE b
      hMaps maxLetter hMax p hp hp1 hμ H hW D hLimit K hK u hu hD₀
    refine ⟨M+blockCost J B,?_⟩
    intro P hPK v t r ht hr
    have h := original_group_entropy_block s hs₀ hδ hD μ maxLetter P.val C B g e σ hde hs hE
      P.property b hMaps t r ht hr v
    have h' := hEmp P v t r (u*r-M) ht (fun w=>hM P hPK w r hr)
    linarith only [h,h']
  · refine ⟨blockCost J B,?_⟩
    intro P _ v t r ht hr
    have h := original_group_entropy_block s hs₀ hδ hD μ maxLetter P.val C B g e σ hde hs hE
      P.property b hMaps t r ht hr v
    have h' := hEmp P v t r 0 ht (fun w=>(entropyAt_band P.val C B μ g s r w.val).1)
    have h'' := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hu) hr
    linarith only [h,h',h'']

end MultiplicativeConvolutions.CompactFamilyOriginalEntropyLower
