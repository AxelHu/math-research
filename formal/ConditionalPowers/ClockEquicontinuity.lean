import ConditionalPowers.ClockTimeMeasurability
import ConditionalPowers.ClockIntegratedCoupling
import Mathlib.Tactic

/-! Equicontinuity for the actual clock averages. Compactness of the
state space bounds the change of a continuous observer uniformly
when both paths have read the same letters. -/
noncomputable section
namespace ConditionalPowers.ClockEquicontinuity
open MeasureTheory Measure Set Filter Topology
open OrdinaryStop ClockReachable JointClockSemigroup ClockStateLaw ClockPositiveSupport
open ClockTimeMeasurability ClockAverageEnvelope ClockIntegratedCoupling
open scoped ENNReal

theorem compact_left_translation_observer {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {K : Set G} (hK : IsCompact K) (f : G→ℝ) (hf : Continuous f)
    {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ v in 𝓝 (1:G), ∀ x∈K, |f (v*x)-f x|<ε := by
  apply hK.eventually_forall_of_forall_eventually
  intro x _
  have H : Continuous (fun w : G×G=>|f (w.1*w.2)-f w.2|) :=
    ((hf.comp (continuous_fst.mul continuous_snd)).sub (hf.comp continuous_snd)).abs
  exact H.continuousAt.eventually_lt continuousAt_const (by simp only [one_mul,sub_self,abs_zero]; exact hε)

variable {I : Type*} [Fintype I] [DecidableEq I] {A G : I→Type*}
variable [∀ i,Fintype (A i)] [∀ i,Nonempty (A i)]
variable [∀ i,MeasurableSpace (A i)] [∀ i,MeasurableSingletonClass (A i)]
variable [∀ i,Group (G i)] [∀ i,TopologicalSpace (G i)] [∀ i,IsTopologicalGroup (G i)]
variable [∀ i,CompactSpace (G i)] [MeasurableSpace (Joint G)] [BorelSpace (Joint G)]

abbrev Cs (A : I→Type*) := ∀ q : I×ℕ,A q.1

def clockMean (p : ∀ i,Measure (A i)) [∀ i,IsProbabilityMeasure (p i)]
    (d : ∀ i,A i→ℝ) (hd : ∀ i b,0<d i b) (U : ∀ i,A i→G i)
    (a : ∀ i,A i) (f : Joint G→ℝ) (T : ℝ) (x : Joint G) : ℝ :=
  (∫ t in Icc 0 T,∫ v,f v ∂actualLaw p d hd U a t x)/T

omit [Fintype I] [DecidableEq I] [∀ i,Fintype (A i)] [∀ i,Nonempty (A i)]
    [∀ i,MeasurableSpace (A i)] [∀ i,MeasurableSingletonClass (A i)]
    [∀ i,TopologicalSpace (G i)] [∀ i,IsTopologicalGroup (G i)] [∀ i,CompactSpace (G i)]
    [MeasurableSpace (Joint G)] [BorelSpace (Joint G)] in
theorem same_stops_left_difference (d : ∀ i,A i→ℝ) (U : ∀ i,A i→G i)
    (x y : Joint G) (t : ℝ) (N : I→ℕ)
    (hx : ∀ i (v : ℕ→A i),t-delay x i≤elapsed (d i) v (N i))
    (hy : ∀ i (v : ℕ→A i),t-delay y i≤elapsed (d i) v (N i))
    (pad : ∀ i,A i) (z : Cs A)
    (h : ∀ i,cutIndex (d i) (t-delay x i) (N i) (hx i) (fun j=>z (i,j))=
      cutIndex (d i) (t-delay y i) (N i) (hy i) (fun j=>z (i,j))) :
    endpoint d U y t N hy pad z=(y*x⁻¹)*endpoint d U x t N hx pad z := by
  let w (i : I) := decodeWord (readClock d (fun i=>t-delay x i) N (hx) pad z i)
  have e : (fun i=>decodeWord (readClock d (fun i=>t-delay y i) N hy pad z i))=w := by
    funext i
    change decodeWord _=decodeWord _
    rw [decode_readClock,decode_readClock,h]
  unfold endpoint
  rw [e]
  change y*element d U t w=(y*x⁻¹)*(x*element d U t w)
  group

omit [∀ i,CompactSpace (G i)] in
theorem clockMean_coupled_bound (p : ∀ i,Measure (A i)) [∀ i,IsProbabilityMeasure (p i)]
    (d : ∀ i,A i→ℝ) (hd : ∀ i b,0<d i b) (U : ∀ i,A i→G i) (a : ∀ i,A i)
    (hmax : ∀ i b,d i b≤d i (a i)) {δ : ℝ} (hδ : 0<δ) (hm : ∀ i b,δ≤d i b)
    {x y : Joint G} (hx : x∈stateSpace d U a) (hy : y∈stateSpace d U a)
    {T K ε : ℝ} (hT : 1≤T) (hε : 0≤ε) (hK : 0≤K) (f : Joint G→ℝ)
    (hf : Continuous f) (hF : ∀ s∈stateSpace d U a,‖f s‖≤K)
    (hClose : ∀ s∈stateSpace d U a, |f ((y*x⁻¹)*s)-f s|≤ε) :
    |clockMean p d hd U a f T y-clockMean p d hd U a f T x|≤
      ε+(2*K)*(δ⁻¹+2)*(∑ i,|delay y i-delay x i|) := by
  let Ω := Cs A
  letI : MeasurableSpace Ω := inferInstanceAs (MeasurableSpace (∀ q : I×ℕ,A q.1))
  let P : Measure Ω := infinitePi (fun q : I×ℕ=>p q.1)
  letI : IsProbabilityMeasure P := inferInstanceAs (IsProbabilityMeasure (infinitePi (fun q : I×ℕ=>p q.1)))
  have hTpos : 0<T := by linarith only [hT]
  obtain ⟨N,hN,hNbound⟩ := clock_horizon_with_linear_bound hT hδ d hm
  let r (t : ℝ) := max 0 (min T t)
  have hr0 (t : ℝ) : 0≤r t := le_max_left _ _
  have hrT (t : ℝ) : r t≤T := max_le hTpos.le (min_le_left _ _)
  have hrid (t : ℝ) (ht : t∈Icc 0 T) : r t=t := by
    change max 0 (min T t)=t
    rw [min_eq_right ht.2,max_eq_right ht.1]
  let H (v : Joint G) (h : v∈stateSpace d U a) (t : ℝ) (i : I) :=
    hN (r t) (delay v i) (hrT t) (state_delay d U a h i).1 i
  let E (v : Joint G) (h : v∈stateSpace d U a) (t : ℝ) (z : Ω) :=
    endpoint d U v (r t) (fun _=>N) (H v h t) a z
  let F (v : Joint G) (h : v∈stateSpace d U a) (t : ℝ) (z : Ω) : ℝ :=
    if t∈Icc 0 T then f (E v h t z) else 0
  have hE (v : Joint G) (h : v∈stateSpace d U a) (t : ℝ) (z : Ω) :
      E v h t z∈stateSpace d U a := endpoint_stays_in_state d U a hmax h (hr0 t) _ _ a z
  have hFm (v : Joint G) (h : v∈stateSpace d U a) :
      Measurable (Function.uncurry (F v h)) := by
    apply Measurable.ite (measurable_fst measurableSet_Icc) _ measurable_const
    apply hf.measurable.comp
    exact timeEndpoint_measurable d U v (fun q : ℝ×Ω=>r q.1)
      (measurable_const.max (measurable_const.min measurable_fst)) Prod.snd
      (fun q=>(measurable_pi_apply q).comp measurable_snd) (fun _=>N) (fun q=>H v h q.1) a
  have hFb (v : Joint G) (h : v∈stateSpace d U a) (t : ℝ) (z : Ω) :
      ‖F v h t z‖≤K := by
    unfold F
    split
    · exact hF _ (hE v h t z)
    · simpa only [norm_zero] using hK
  let μ : Measure ℝ := volume.restrict (Icc 0 T)
  letI : IsFiniteMeasure μ := ⟨by
    simp only [μ,Measure.restrict_apply_univ,Real.volume_Icc]
    exact ENNReal.ofReal_lt_top⟩
  have hFi (v : Joint G) (h : v∈stateSpace d U a) :
      Integrable (Function.uncurry (F v h)) (μ.prod P) := by
    apply Integrable.of_mem_Icc (-K) K (hFm v h).aemeasurable
    exact ae_of_all _ (fun q=>by
      have B := hFb v h q.1 q.2
      rw [Real.norm_eq_abs,abs_le] at B
      exact B)
  have hExpected (v : Joint G) (h : v∈stateSpace d U a) :
      (∫ t in Icc 0 T,∫ z,F v h t z ∂P) =
      (∫ t in Icc 0 T,∫ s,f s ∂actualLaw p d hd U a t v) := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro t ht
    have e (z : Ω) : F v h t z=f (endpoint d U v t _ (cutoff_spec d hd (fun i=>t-delay v i)) a z) := by
      dsimp only [F]
      rw [if_pos ht]
      unfold E
      have H := endpoint_eq_of_bounds d U v (r t) (fun _=>N)
        (cutoff d hd (fun i=>r t-delay v i)) (H v h t)
        (cutoff_spec d hd (fun i=>r t-delay v i)) a z
      exact (congrArg f H).trans (congrArg (fun s : ℝ=>
        f (endpoint d U v s _ (cutoff_spec d hd (fun i=>s-delay v i)) a z)) (hrid t ht))
    simp_rw [e]
    unfold actualLaw
    exact (integral_map (endpoint_measurable d U v t _ _ a).aemeasurable
      hf.measurable.aestronglyMeasurable).symm
  have hGeneral := averaged_clock_error P d (fun (q : Ω) i j=>q (i,j))
    (fun i=>delay y i) (fun i=>delay x i) N (T:=T) (L:=δ⁻¹+2) (C:=2*K) (ε:=ε)
    hTpos hNbound hε (by positivity) (F y hy) (F x hx) (hFi y hy) (hFi x hx)
    (fun t q=>(norm_sub_le _ _).trans (by linarith [hFb y hy t q,hFb x hx t q]))
    (fun z t hGood=>by
      by_cases ht : t∈Icc 0 T
      · have hSync (i : I) := synchronized_of_not_bad d (fun i j=>z (i,j))
          (fun i=>delay y i) (fun i=>delay x i) N t
          (fun i=>hN t (delay y i) ht.2 (state_delay d U a hy i).1 i)
          (fun i=>hN t (delay x i) ht.2 (state_delay d U a hx i).1 i) hGood i
        have hSame : E y hy t z=(y*x⁻¹)*E x hx t z := by
          apply same_stops_left_difference
          intro i
          simpa only [hrid t ht] using (hSync i).symm
        simp only [F,if_pos ht,hSame,Real.norm_eq_abs]
        exact hClose _ (hE x hx t z)
      · simp only [F,if_neg ht,sub_self,norm_zero]
        exact hε)
  rw [hExpected y hy,hExpected x hx] at hGeneral
  unfold clockMean
  rw [←sub_div,abs_div,abs_of_pos hTpos]
  exact hGeneral


/-- Equicontinuity in the compact clock-state topology, uniformly
over the entire family of averaging times at least one. -/
theorem clockMean_equicontinuous_at (p : ∀ i,Measure (A i)) [∀ i,IsProbabilityMeasure (p i)]
    (d : ∀ i,A i→ℝ) (hd : ∀ i b,0<d i b) (U : ∀ i,A i→G i) (a : ∀ i,A i)
    (hmax : ∀ i b,d i b≤d i (a i)) {δ : ℝ} (hδ : 0<δ) (hm : ∀ i b,δ≤d i b)
    {x : Joint G} (hx : x∈stateSpace d U a)
    (f : Joint G→ℝ) (hf : Continuous f) {η : ℝ} (hη : 0<η) :
    ∀ᶠ y in 𝓝[stateSpace d U a] x,∀ T,1≤T →
      |clockMean p d hd U a f T y-clockMean p d hd U a f T x|<η := by
  let S := stateSpace d U a
  have hS : IsCompact S := state_compact d U a
  obtain ⟨K,hK⟩ := (hS.image hf.norm).bddAbove
  have hF (v : Joint G) (hv : v∈S) : ‖f v‖≤K := hK ⟨v,hv,rfl⟩
  have hK0 : 0≤K := (norm_nonneg (f x)).trans (hF x hx)
  have H := compact_left_translation_observer hS f hf (show 0<η/2 by positivity)
  have eNear : ∀ᶠ y in 𝓝 x,∀ v∈S,|f ((y*x⁻¹)*v)-f v|<η/2 := by
    have h : Tendsto (fun y=>y*x⁻¹) (𝓝 x) (𝓝 (1:Joint G)) := by
      have hc : Continuous (fun y : Joint G=>y*x⁻¹) := continuous_id.mul continuous_const
      have hh : Tendsto (fun y=>y*x⁻¹) (𝓝 x) (𝓝 (x*x⁻¹)) := hc.continuousAt.tendsto
      rwa [mul_inv_cancel] at hh
    exact h.eventually H
  let L : ℝ := (2*K)*(δ⁻¹+2)
  have hL : 0≤L := by dsimp only [L]; positivity
  have hL' : 0<L+1 := by linarith only [hL]
  have eDelay : ∀ᶠ y in 𝓝 x, ∑ i, |delay y i-delay x i|<η/(2*(L+1)) := by
    have H' : Continuous (fun y : Joint G=>∑ i,|delay y i-delay x i|) :=
      continuous_finset_sum _ (fun i _=>((continuous_delay i).sub continuous_const).abs)
    apply H'.continuousAt.eventually_lt continuousAt_const
    simp only [sub_self,abs_zero,Finset.sum_const_zero]
    exact div_pos hη (by positivity)
  filter_upwards [self_mem_nhdsWithin, eNear.filter_mono nhdsWithin_le_nhds,
    eDelay.filter_mono nhdsWithin_le_nhds] with y hy hN hD t ht
  have H' := clockMean_coupled_bound p d hd U a hmax hδ hm hx hy ht
    (show 0≤η/2 by positivity) hK0 f hf hF (fun v hv=>(hN v hv).le)
  have hs : 0≤∑ i,|delay y i-delay x i| := Finset.sum_nonneg (fun _ _=>abs_nonneg _)
  have H₁ := (lt_div_iff₀ (show 0<2*(L+1) by positivity)).mp hD
  have H₂ : L*(∑ i,|delay y i-delay x i|)<η/2 := by nlinarith only [H₁,hs]
  exact H'.trans_lt (by change η/2+L*(∑ i,|delay y i-delay x i|)<η; linarith only [H₂])


#print axioms compact_left_translation_observer
#print axioms same_stops_left_difference
#print axioms clockMean_coupled_bound
#print axioms clockMean_equicontinuous_at
end ConditionalPowers.ClockEquicontinuity
