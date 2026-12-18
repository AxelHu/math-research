import ConditionalPowers.ClockCesaroStationarity
import ConditionalPowers.ClockLimit
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Tactic

/-! For all bounded continuous ambient observers, the actual
independent-address clock averages converge uniformly over the closed
clock state space, to the normalized joint Haar survival integral. -/
noncomputable section
namespace ConditionalPowers.ClockUniformLimit
open MeasureTheory Measure Set Filter Topology BoundedContinuousFunction
open ClockStateLaw ClockReachable ClockPositiveSupport JointClockSemigroup
open ClockHaarMass ClockActualInvariant ClockStateKernel ClockCesaroStationarity
open ClockEquicontinuity ClockLimit
open scoped ENNReal

variable {I : Type*} [Fintype I] [DecidableEq I] {A G : I→Type*}
variable [∀ i,Fintype (A i)] [∀ i,Nonempty (A i)] [∀ i,DecidableEq (A i)]
variable [∀ i,MeasurableSpace (A i)] [∀ i,MeasurableSingletonClass (A i)]
variable [∀ i,Group (G i)] [∀ i,TopologicalSpace (G i)] [∀ i,IsTopologicalGroup (G i)]
variable [∀ i,CompactSpace (G i)] [∀ i,FirstCountableTopology (G i)]
variable [MeasurableSpace (Joint G)] [BorelSpace (Joint G)] [MeasurableMul₂ (Joint G)]
variable [MeasurableSingletonClass (Joint G)]

omit [MeasurableMul₂ (Joint G)] [MeasurableSingletonClass (Joint G)] in
theorem dense_state_kernel_supports
    (p : ∀ i,Measure (A i)) [∀ i,IsProbabilityMeasure (p i)]
    (hpos : ∀ i b,0<p i {b}) (d : ∀ i,A i→ℝ) (hd : ∀ i b,0<d i b)
    (U : ∀ i,A i→G i) (a : ∀ i,A i) (hmax : ∀ i b,d i b≤d i (a i))
    [HereditarilyLindelofSpace (stateSpace d U a)] (x : stateSpace d U a) :
    Dense (⋃ t : Ici (0:ℝ),(stateKernel p d hd U a (t:ℝ) x).support) := by
  let S := stateSpace d U a
  let co : S→Joint G := Subtype.val
  let K (t : Ici (0:ℝ)) := stateKernel p d hd U a (t:ℝ) x
  have hClosed : IsClosed S := isClosed_closure
  have he := hClosed.isClosedEmbedding_subtypeVal
  have hSupp (t : Ici (0:ℝ)) :
      (actualLaw p d hd U a (t:ℝ) (x:Joint G)).support⊆co '' (K t).support := by
    rw [← stateKernel_map p d hd U a hmax t.2 x]
    have hc : IsClosed (co '' (K t).support) := he.isClosedMap _ Measure.isClosed_support
    apply Measure.support_subset_of_isClosed hc
    refine (ae_map_iff measurable_subtype_coe.aemeasurable hc.measurableSet).mpr ?_
    have H : ∀ᵐ y ∂K t,y∈(K t).support := Measure.support_mem_ae
    exact H.mono (fun y hy=>mem_image_of_mem co hy)
  have hAll :
      (⋃ t : Ici (0:ℝ),(actualLaw p d hd U a (t:ℝ) (x:Joint G)).support)⊆
      co '' (⋃ t : Ici (0:ℝ),(K t).support) := by
    rw [Set.image_iUnion]
    exact Set.iUnion_mono hSupp
  intro y
  rw [he.isEmbedding.closure_eq_preimage_closure_image]
  exact closure_mono hAll (by
    rw [support_union_closure_eq_state p hpos d hd U a hmax x.2]
    exact y.2)

theorem clockMean_uniform_haar
    [TopologicalSpace.MetrizableSpace (Joint G)]
    (p : ∀ i,Measure (A i)) [∀ i,IsProbabilityMeasure (p i)] (hpos : ∀ i b,0<p i {b})
    (d : ∀ i,A i→ℝ) (hd : ∀ i b,0<d i b) (U : ∀ i,A i→G i)
    [MeasurableMul (clockSubgroup d U)]
    (a : ∀ i,A i) (hmax : ∀ i b,d i b≤d i (a i)) {δ : ℝ} (hδ : 0<δ) (hm : ∀ i b,δ≤d i b)
    (f : (Joint G)→ᵇℝ) {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ T : ℝ in atTop,∀ x∈stateSpace d U a,
      |clockMean p d hd U a f T x-
        (∫ y : clockSubgroup d U,f (y:Joint G) ∂equilibriumLaw p d U)|<ε := by
  let S := stateSpace d U a
  letI : MetricSpace S := TopologicalSpace.metrizableSpaceMetric S
  letI : CompactSpace S := isCompact_iff_compactSpace.mp (state_compact d U a)
  letI : Nonempty S := ⟨⟨1,identity_in_state d U a (fun i=>hd i (a i))⟩⟩
  let σ := stateEquilibrium p d U a (fun i=>hd i (a i))
  letI : IsProbabilityMeasure (equilibriumLaw p d U) :=
    equilibriumLaw_probability p d U _ hmax hδ hm
  letI : IsProbabilityMeasure σ := isProbabilityMeasure_map
    ((restrictToState_measurable d U a _).comp measurable_subtype_coe).aemeasurable
  let g (T : Ici (1:ℝ)) (x : S) := clockMean p d hd U a f (T:ℝ) (x:Joint G)
  have hEqui : Equicontinuous g := by
    intro x
    rw [Metric.equicontinuousAt_iff_right]
    intro η hη
    have h := clockMean_equicontinuous_at p d hd U a hmax hδ hm x.2 f f.continuous hη
    rw [nhdsWithin_eq_map_subtype_coe x.2,Filter.eventually_map] at h
    refine h.mono (fun y hy T=>?_ )
    simpa only [Real.dist_eq,abs_sub_comm,g] using hy T T.2
  let B (T : Ici (1:ℝ)) : S→ᵇℝ := BoundedContinuousFunction.mkOfCompact ⟨g T,hEqui.continuous T⟩
  let K (t : Ici (0:ℝ)) (x : S) := stateKernel p d hd U a (t:ℝ) x
  let c := ∫ y : clockSubgroup d U,f (y:Joint G) ∂equilibriumLaw p d U
  have hB (T : Ici (1:ℝ)) (x : S) : ‖B T x‖≤‖f‖ := by
    have ht : 0<(T:ℝ) := zero_lt_one.trans_le T.2
    have hU (t : ℝ) : ‖∫ y,f y ∂actualLaw p d hd U a t (x:Joint G)‖≤‖f‖ := by
      simpa only [probReal_univ,mul_one] using
        norm_integral_le_of_norm_le_const (μ:=actualLaw p d hd U a t (x:Joint G))
          (f:=f) (C:=‖f‖) (ae_of_all _ f.norm_coe_le_norm)
    have h := norm_integral_le_of_norm_le_const (μ:=volume.restrict (Icc 0 (T:ℝ)))
      (f:=fun t=>∫ y,f y ∂actualLaw p d hd U a t (x:Joint G)) (C:=‖f‖) (ae_of_all _ hU)
    simp only [measureReal_def,Measure.restrict_apply_univ,Real.volume_Icc,sub_zero,
      ENNReal.toReal_ofReal ht.le] at h
    change ‖((∫ t in Icc 0 (T:ℝ),∫ y,f y ∂actualLaw p d hd U a t (x:Joint G))/(T:ℝ))‖≤‖f‖
    rw [norm_div,Real.norm_of_nonneg ht.le,div_le_iff₀ ht]
    exact h
  have hEquiRange : Equicontinuous ((↑) : Set.range B→S→ℝ) := by
    intro x
    rw [Metric.equicontinuousAt_iff_right]
    intro η hη
    refine ((Metric.equicontinuousAt_iff_right.mp (hEqui x)) η hη).mono (fun y hy u=>?_ )
    obtain ⟨T,hT⟩ := u.2
    rw [← hT]
    exact hy T
  have hMean : Tendsto (fun T=>∫ x,B T x ∂σ) atTop (𝓝 c) := by
    have H (T : Ici (1:ℝ)) : (∫ x,B T x ∂σ)=c :=
      clockMean_retains_equilibrium_mean p d hd U a hmax hδ hm f f.continuous.measurable
        f.norm_coe_le_norm (zero_lt_one.trans_le T.2)
    simp_rw [H]
    exact tendsto_const_nhds
  have hAsym (t : Ici (0:ℝ)) (x : S) :
      Tendsto (fun T=>(∫ y,B T y ∂K t x)-B T x) atTop (𝓝 0) := by
    apply squeeze_zero_norm'
    · exact Eventually.of_forall (fun T=>
        clockMean_state_harmonicity_bound p d hd U a hmax f f.continuous.measurable
          f.norm_coe_le_norm x t.2 (zero_lt_one.trans_le T.2))
    · apply tendsto_comp_val_Ici_atTop.mpr
      simpa only [div_eq_mul_inv,mul_zero] using
        tendsto_inv_atTop_zero.const_mul (2*‖f‖*(t:ℝ))
  have H := equicontinuous_markov_average σ K
    (dense_state_kernel_supports p hpos d hd U a hmax) B atTop c ‖f‖
    (fun T x=>abs_le.mp (hB T x)) hEquiRange hMean hAsym
  have H' := (Metric.tendsto_nhds.mp H) ε hε
  rw [← map_val_Ici_atTop (1:ℝ),Filter.eventually_map]
  filter_upwards [H'] with T hT x hx
  have e := BoundedContinuousFunction.dist_coe_le_dist
    (f:=B T) (g:=BoundedContinuousFunction.const S c) ⟨x,hx⟩
  exact lt_of_le_of_lt (by simpa only [Real.dist_eq] using e) hT

#print axioms clockMean_uniform_haar
end ConditionalPowers.ClockUniformLimit
