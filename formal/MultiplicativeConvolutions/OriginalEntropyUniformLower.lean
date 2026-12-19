import MultiplicativeConvolutions.HaarStationaryEntropyRate
import MultiplicativeConvolutions.EntropyOffsetAveraging
import MultiplicativeConvolutions.ClockCesaroAllObservables

/-! Uniform growth and uniform lower entropy increments from any single
continuous block minorant with stationary mean above the proposed
rate. Uses the original compact-clock Cesaro theorem and exact averaging
over initial offsets. -/
noncomputable section
namespace MultiplicativeConvolutions.OriginalEntropyUniformLower

open Set MeasureTheory Filter Topology ProbabilityTheory
open MultiplicativeConvolutions.ActualRenewalState
open MultiplicativeConvolutions.ActualClockRescaling
open MultiplicativeConvolutions.BernoulliPrefixLaw
open MultiplicativeConvolutions.CompactSubsystemCoding
open MultiplicativeConvolutions.SignedClockGroup
open MultiplicativeConvolutions.ClockHaarDensity
open MultiplicativeConvolutions.ClockCesaroAllObservables
open MultiplicativeConvolutions.CompactClockStateSpace
open MultiplicativeConvolutions.InvariantCompactClockState
open MultiplicativeConvolutions.CompactClockHarmonic
open MultiplicativeConvolutions.AveragedClockCoupling
open MultiplicativeConvolutions.JointClockMeasurability
open MultiplicativeConvolutions.ClockMatrixObservations
open MultiplicativeConvolutions.AveragedOriginalClockEntropy
open MultiplicativeConvolutions.OriginalClockBlockEntropy
open MultiplicativeConvolutions.HaarStationaryEntropyRate
open MultiplicativeConvolutions.EntropyOffsetAveraging
open scoped Classical ENNReal BigOperators BoundedContinuousFunction

variable {I : Type*} [Fintype I] {m : I→ℕ} [∀ i,NeZero (m i)]
    (s : ∀ i,Fin (m i)→ℝ) (hs₀ : ∀ i j,0 < |s i j|)
    {δ : ℝ} (hδ : 0<δ) (hD : ∀ i j,δ≤clockDuration (s i) j)
    (μ : ∀ i,Measure (Fin (m i))) [∀ i,IsProbabilityMeasure (μ i)]
    (maxLetter : ∀ i,Fin (m i))
    (hMax : ∀ i j,clockDuration (s i) j≤clockDuration (s i) (maxLetter i))

abbrev admissible := clockStateSpace s (fun i=>clockDuration (s i) (maxLetter i))

omit [∀ i,NeZero (m i)] in
include hs₀ in
theorem expectReal_measurable_time (f : clockGroup s→ℝ) (hf : Measurable f) (v : clockGroup s) :
    Measurable (fun t : ℝ=>expectReal s hδ hD μ t f v) := by
  have hm : Measurable (fun q : ℝ×Path m=>f (groupAdvance s hδ hD q.1 v q.2)) :=
    hf.comp ((measurable_joint_groupAdvance s hs₀ hδ hD).comp
      (measurable_fst.prodMk (measurable_const.prodMk measurable_snd)))
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

omit [∀ i,NeZero (m i)] in
include hs₀ in
theorem expectReal_bounded_signed (t : ℝ) (f : clockGroup s→ℝ) (hf : Measurable f)
    (v : clockGroup s) (M : ℝ) (hF : ∀ z,|f z|≤M) : |expectReal s hδ hD μ t f v|≤M := by
  let P := Measure.pi (fun i=>law (μ i))
  have hm : Measurable (fun x : Path m=>f (groupAdvance s hδ hD t v x)) :=
    hf.comp ((measurable_joint_groupAdvance s hs₀ hδ hD).comp
      (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
  have hI : Integrable (fun x : Path m=>f (groupAdvance s hδ hD t v x)) P :=
    Integrable.of_bound hm.aestronglyMeasurable M (Eventually.of_forall fun x=>by simpa only [Real.norm_eq_abs] using hF _)
  unfold expectReal
  refine abs_integral_le_integral_abs.trans ?_
  exact (integral_mono_ae hI.abs (integrable_const M) (Eventually.of_forall fun _=>hF _)).trans_eq
    (by simp [integral_const])

variable {J : Type*} [Fintype J] {E : I→Set ℝ} {V : I→Type*}
    [∀ i,MeasurableSpace (V i)] [∀ i,MeasurableSingletonClass (V i)] [∀ i,Fintype (V i)]
    (P : J→I→ℝ) (C : ∀ i,CodingData (E i) (m i)) (B : ℕ)
    (g : ∀ i,Fin (m i)→V i) (e σ : ∀ i,V i→ℝ)
    (hde : ∀ i j,clockDuration (s i) j=e i (g i j))
    (hs : ∀ i j,s i j=σ i (g i j)) (hE : ∀ i l,δ≤e i l)
    (hB : ∀ j,diameterBudget P C j≤B)
    (b : ∀ i,Fin (m i)→ℝ) (hMaps : ∀ i j z,((C i).S j).map z=b i j+s i j*z)

set_option maxHeartbeats 1500000 in
include hs₀ hδ hD hde hs hE hB hMaps in
theorem original_group_entropy_block (t u : ℝ) (ht : 0≤t) (hu : 0≤u) (v : admissible s maxLetter) :
    entropyAt P C B μ g s t v.val+
      expectReal s hδ hD μ t (entropyAt P C B μ g s u) v.val-blockCost J B≤
        entropyAt P C B μ g s (t+u) v.val := by
  have hEq : expectReal s hδ hD μ t (entropyAt P C B μ g s u) v.val =
      ∫ x,averageEntropy P C B μ g u (advance s hδ hD t (embedState v.val.val) x)
        ∂Measure.pi (fun i=>law (μ i)) := by
    apply integral_congr_ae
    apply Eventually.of_forall
    intro x
    change averageEntropy P C B μ g u (embedState (groupAdvance s hδ hD t v.val x).val)=_
    rw [embed_groupAdvance s hs₀ hδ hD]
  rw [hEq]
  exact averaged_original_clock_superadditivity P C B μ g s e σ hde hs hδ hD hE hB b hMaps
    hs₀ t u ht hu (embedState v.val.val) (embedded_validSlope v.val.val)
    (fun i=>(stateSpace_delays s _ v.val v.property i).1)

variable (p : ∀ i,Fin (m i)→ℝ) (hp : ∀ i j,0<p i j) (hp1 : ∀ i,∑ j,p i j=1)
  (hμ : ∀ i j,μ i {j}=ENNReal.ofReal (p i j)) (H : Measure (clockGroup s)) [H.IsAddHaarMeasure]
  {W : ℝ} (hW : ∀ i j,clockDuration (s i) j≤W)

set_option maxHeartbeats 2200000 in
include hs₀ hδ hD hMax hp hp1 hμ hW in
theorem time_average_lower_from_minorant (j u : ℝ)
    (f : admissible s maxLetter→ᵇ ℝ)
    (hMean : j*u<∫ v,liftObservable (admissible s maxLetter) f v ∂normalized s p H) :
    ∃ R₀ : ℝ,∀ (v : admissible s maxLetter) (T : ℝ),R₀≤T→
      T*(j*u)≤∫ t in 0..T,expectReal s hδ hD μ t (liftObservable (admissible s maxLetter) f) v.val := by
  let M := normalized s p H
  let F := liftObservable (admissible s maxLetter) f
  let Λ := ∫ v,F v ∂M
  have hUC := uniform_all_continuous s hs₀ hδ hD μ maxLetter hMax p hp hp1 hμ H hW f
    (Λ-j*u) (sub_pos.mpr hMean)
  obtain ⟨R,hR⟩ := eventually_atTop.mp hUC
  let R₀ := max R 1
  have hTime (v : admissible s maxLetter) : ∀ T≥R₀,
      (∫ t in 0..T,expectReal s hδ hD μ t F v.val)≥T*(j*u) := by
    intro T hT
    have hT₀ : 0<T := zero_lt_one.trans_le ((le_max_right R 1).trans hT)
    have hU := hR T ((le_max_left R 1).trans hT) v
    change |averageReal s hδ hD μ T F v.val-Λ|<Λ-j*u at hU
    have hU' : j*u≤averageReal s hδ hD μ T F v.val := by linarith only [(abs_lt.mp hU).1]
    rw [averageReal] at hU'
    rw [intervalIntegral.integral_of_le hT₀.le,←integral_Icc_eq_integral_Ioc]
    exact (le_div_iff₀ hT₀).mp hU' |>.trans' (le_of_eq (mul_comm _ _))
  exact ⟨R₀,hTime⟩

set_option maxHeartbeats 2200000 in
include hs₀ hδ hD hMax hde hs hE hB hMaps in
theorem lower_rate_with_given_time_average (j : ℝ) (hj : 0<j) (u : ℝ) (hu : 0≤u)
    (f : admissible s maxLetter→ᵇ ℝ)
    (hf : ∀ v : admissible s maxLetter,f v≤entropyAt P C B μ g s j v.val-blockCost J B)
    (R₀ : ℝ) (hTime : ∀ (v : admissible s maxLetter) (T : ℝ),R₀≤T→
      T*(j*u)≤∫ t in 0..T,expectReal s hδ hD μ t (liftObservable (admissible s maxLetter) f) v.val)
    (v : admissible s maxLetter) (r : ℝ) (hr : 0≤r) :
    u*r-(u*(max R₀ 0+2*j)+max (blockCost J B) 0)≤entropyAt P C B μ g s r v.val := by
  let F := liftObservable (admissible s maxLetter) f

  have hFM : Measurable F := measurable_liftObservable isClosed_closure.measurableSet f f.continuous.measurable
  have hFB (v : clockGroup s) : |F v|≤‖f‖ := by
    unfold F liftObservable
    split
    · exact f.norm_coe_le_norm _
    · simp
  let A (t : ℝ) := entropyAt P C B μ g s t v.val
  let E' (t : ℝ) := expectReal s hδ hD μ t F v.val
  have hEI (q r : ℝ) : IntervalIntegrable E' volume q r := by
    rw [intervalIntegrable_iff]
    have hVol : volume (uIoc q r)≠∞ :=
      ((measure_mono uIoc_subset_uIcc).trans_lt isCompact_uIcc.measure_lt_top).ne
    letI : IsFiniteMeasure (volume.restrict (uIoc q r)) := isFiniteMeasure_restrict.mpr hVol
    exact Integrable.of_bound (expectReal_measurable_time s hs₀ hδ hD μ F hFM v.val).aestronglyMeasurable
      ‖f‖ (Eventually.of_forall fun t=>by
        rw [Real.norm_eq_abs]
        exact expectReal_bounded_signed s hs₀ hδ hD μ t F hFM v.val ‖f‖ hFB)
  have hcomp (t : ℝ) (ht : 0≤t) :
      E' t+blockCost J B≤expectReal s hδ hD μ t (entropyAt P C B μ g s j) v.val := by
    let ν := Measure.pi (fun i=>law (μ i))
    let G x := groupAdvance s hδ hD t v.val x
    have hm : Measurable G := (measurable_joint_groupAdvance s hs₀ hδ hD).comp
      (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    have hFi : Integrable (fun x : Path m=>F (G x)) ν :=
      Integrable.of_bound (hFM.comp hm).aestronglyMeasurable ‖f‖ (Eventually.of_forall fun x=>hFB _)
    have hAi : Integrable (fun x : Path m=>entropyAt P C B μ g s j (G x)) ν :=
      Integrable.of_bound ((measurable_entropyAt P C B μ g s j).comp hm).aestronglyMeasurable _
        (Eventually.of_forall fun x=>by
          rw [Real.norm_of_nonneg (entropyAt_band P C B μ g s j (G x)).1]
          exact (entropyAt_band P C B μ g s j (G x)).2)
    have h := integral_mono (hFi.add (integrable_const (blockCost J B))) hAi (fun x=>by
      have hG : G x∈admissible s maxLetter :=
        groupAdvance_preserves_stateSpace s hs₀ hδ hD _ hMax v.val v.property x ht
      change (if h : G x∈admissible s maxLetter then f ⟨G x,h⟩ else 0)+blockCost J B≤_
      rw [dif_pos hG]
      linarith only [hf ⟨G x,hG⟩])
    rw [integral_add' hFi (integrable_const (blockCost J B)),integral_const] at h
    have hν : ν.real Set.univ=1 := by simp [ν]
    rw [hν,one_smul] at h
    exact h
  have hLen (q r : ℝ) (hq : 0≤q) (hrq : q≤r) : A q-blockCost J B≤A r := by
    have h := original_group_entropy_block s hs₀ hδ hD μ maxLetter P C B g e σ hde hs hE hB b hMaps
      q (r-q) hq (sub_nonneg.mpr hrq) v
    rw [add_sub_cancel] at h
    have hp0 : 0≤expectReal s hδ hD μ q (entropyAt P C B μ g s (r-q)) v.val :=
      integral_nonneg fun x=>(entropyAt_band P C B μ g s (r-q) _).1
    change A q+expectReal s hδ hD μ q (entropyAt P C B μ g s (r-q)) v.val-blockCost J B≤A r at h
    linarith only [h,hp0]
  have hStep (t : ℝ) (ht : 0≤t) : A t+E' t≤A (t+j) := by
    have h := original_group_entropy_block s hs₀ hδ hD μ maxLetter P C B g e σ hde hs hE hB b hMaps
      t j ht hj.le v
    change A t+expectReal s hδ hD μ t (entropyAt P C B μ g s j) v.val-blockCost J B≤A (t+j) at h
    linarith only [h,hcomp t ht]
  exact real_time_uniform_linear_lower A E' hj (blockCost J B) u R₀ hu
    (fun t _=>(entropyAt_band P C B μ g s t v.val).1) hStep hLen hEI (hTime v) r hr


set_option maxHeartbeats 2200000 in
include hs₀ hδ hD hMax hde hs hE hB hMaps hp hp1 hμ hW in
theorem uniform_lower_rate_from_minorant (j : ℝ) (hj : 0<j) (u : ℝ) (hu : 0≤u)
    (f : admissible s maxLetter→ᵇ ℝ)
    (hf : ∀ v : admissible s maxLetter,f v≤entropyAt P C B μ g s j v.val-blockCost J B)
    (hMean : j*u<∫ v,liftObservable (admissible s maxLetter) f v ∂normalized s p H) :
    ∃ K : ℝ,∀ (v : admissible s maxLetter) (r : ℝ),0≤r→
      u*r-K≤entropyAt P C B μ g s r v.val := by
  obtain ⟨R₀,hTime⟩ := time_average_lower_from_minorant s hs₀ hδ hD μ maxLetter hMax p hp hp1 hμ H hW j u f hMean
  exact ⟨u*(max R₀ 0+2*j)+max (blockCost J B) 0,fun v r hr=>
    lower_rate_with_given_time_average s hs₀ hδ hD μ maxLetter hMax P C B g e σ hde hs hE hB b hMaps
      j hj u hu f hf R₀ hTime v r hr⟩

end MultiplicativeConvolutions.OriginalEntropyUniformLower
