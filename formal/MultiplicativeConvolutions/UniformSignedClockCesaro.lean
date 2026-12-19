import MultiplicativeConvolutions.ClockClusterProperties

/-! Uniform convergence of Cesàro averages for the original signed
Bernoulli clocks in the invariant compact state space. -/
noncomputable section
namespace MultiplicativeConvolutions.UniformSignedClockCesaro

open Filter MeasureTheory Set Topology
open MultiplicativeConvolutions.ActualClockRescaling
open MultiplicativeConvolutions.ActualRenewalState
open MultiplicativeConvolutions.BernoulliPrefixLaw
open MultiplicativeConvolutions.SignedClockGroup
open MultiplicativeConvolutions.ClockHaarDensity
open MultiplicativeConvolutions.CompactClockStateSpace
open MultiplicativeConvolutions.InvariantCompactClockState
open MultiplicativeConvolutions.JointClockMeasurability
open MultiplicativeConvolutions.AveragedClockCoupling
open MultiplicativeConvolutions.CompactClockHarmonic
open MultiplicativeConvolutions.ClockAverageCompactFamily
open MultiplicativeConvolutions.ClockContinuousMeanFunctionals
open MultiplicativeConvolutions.ClockClusterProperties
open scoped Classical BoundedContinuousFunction BigOperators ENNReal
variable {I : Type*} [Fintype I] {n : I→ℕ} [∀ i,NeZero (n i)]
variable (s : ∀ i,Fin (n i)→ℝ) (hs : ∀ i j,0 < |s i j|) {a : ℝ} (ha : 0<a)
  (hA : ∀ i j,a≤clockDuration (s i) j) (μ : ∀ i,Measure (Fin (n i))) [∀ i,IsProbabilityMeasure (μ i)]
  (b : ∀ i,Fin (n i)) (hB : ∀ i j,clockDuration (s i) j≤clockDuration (s i) (b i))

local notation "B" => (fun i=>clockDuration (s i) (b i))
local notation "C" => clockStateSpace s B

include hs hB in
theorem harmonic_is_constant
    (p : ∀ i,Fin (n i)→ℝ) (hp : ∀ i j,0<p i j) (hμ : ∀ i j,μ i {j}=ENNReal.ofReal (p i j))
    (g : C →ᵇ ℝ) (hg : ∀ (v : C) t,0≤t→expectReal s ha hA μ t (liftObservable C g) v.val=g v) :
    ∃ c : ℝ,g=BoundedContinuousFunction.const C c := by
  letI : CompactSpace C := isCompact_iff_compactSpace.mp (isCompact_stateSpace s B)
  have hZ : (0:clockGroup s)∈C := subset_closure (fun i=>⟨by simp [delay],ha.trans_le (hA i (b i))⟩)
  letI : Nonempty C := ⟨⟨0,hZ⟩⟩
  obtain ⟨v,_,hv⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty g.continuous.continuousOn
  let F (z : C) := g v-g z
  have hF : Continuous F := continuous_const.sub g.continuous
  have hF0 (z : C) : 0≤F z := sub_nonneg.mpr (hv (Set.mem_univ z))
  have hE (t : ℝ) (ht : 0≤t) : expectReal s ha hA μ t (liftObservable C F) v.val=0 := by
    let P := Measure.pi (fun i=>law (μ i))
    let G (x : Path n) := liftObservable C g (groupAdvance s ha hA t v.val x)
    have hM : Measurable G :=
      (measurable_liftObservable isClosed_closure.measurableSet g g.continuous.measurable).comp
        ((measurable_joint_groupAdvance s hs ha hA).comp (measurable_const.prodMk
          (measurable_const.prodMk measurable_id)))
    have hI : Integrable G P := Integrable.of_bound hM.aestronglyMeasurable ‖g‖
      (Filter.Eventually.of_forall fun x=>liftObservable_band g _)
    have hEq (x : Path n) : liftObservable C F (groupAdvance s ha hA t v.val x)=g v-G x := by
      have hX := groupAdvance_preserves_stateSpace s hs ha hA B hB v.val v.property x ht
      simp only [G,liftObservable,dif_pos hX,F]
    unfold expectReal
    simp_rw [hEq]
    rw [integral_sub (integrable_const _) hI,integral_const]
    change (P univ).toReal*g v-expectReal s ha hA μ t (liftObservable C g) v.val=_
    rw [hg v t ht]
    simp
  have hC := nonnegative_harmonic_zero_on_stateSpace s hs ha hA p μ hp hμ b hB v.val v.property F hF hF0 hE
  refine ⟨g v,BoundedContinuousFunction.ext fun z=>?_⟩
  exact (sub_eq_zero.mp (hC z)).symm

theorem uniform_signed_clock_cesaro
    (p : ∀ i,Fin (n i)→ℝ) (hp : ∀ i j,0<p i j) (hp1 : ∀ i,∑ j,p i j=1)
    (hμ : ∀ i j,μ i {j}=ENNReal.ofReal (p i j)) (U : Measure (clockGroup s)) [U.IsAddHaarMeasure]
    {L : ℝ} (hL : ∀ i j,clockDuration (s i) j≤L)
    (f : clockGroup s→ℝ) (hf : Continuous f) (h0 : ∀ z,0≤f z)
    (M : ℝ) (hM : 0≤M) (hF : ∀ z,f z≤M) :
    Tendsto (avgFamily s hs ha hA μ B hB f hf h0 M hM hF) atTop
      (𝓝 (BoundedContinuousFunction.const C (∫ z,f z ∂normalized s p U))) := by
  let A := avgFamily s hs ha hA μ B hB f hf h0 M hM hF
  let Q := normalized s p U
  letI : IsProbabilityMeasure Q := normalized_probability s p (fun i j=>(hp i j).le) hp1 ha hA hL U
  have hAcomp : IsCompact (closure (Set.range A)) := avgFamily_compactClosure s hs ha hA μ B hB f hf h0 M hM hF
  apply hAcomp.tendsto_nhds_of_unique_mapClusterPt (Filter.Eventually.of_forall fun T=>subset_closure (mem_range_self T))
  intro g _ hg
  have hHar := cluster_is_harmonic s hs ha hA μ B hB f hf h0 M hM hF g hg
  obtain ⟨c,rfl⟩ := harmonic_is_constant s hs ha hA μ b hB p hp hμ g hHar
  have H := cluster_has_stationary_mean s hs ha hA μ B hB f hf h0 M hM hF
    p (fun i j=>(hp i j).le) hp1 hμ U hL (BoundedContinuousFunction.const C c) hg
  have hQ := normalized_carried_by_stateSpace s p B hB U
  have he : meanLift Q (BoundedContinuousFunction.const C c)=c := by
    unfold meanLift
    have hi : (∫ z,liftObservable C (BoundedContinuousFunction.const C c) z ∂Q)=
        ∫ _ : clockGroup s,c ∂Q := by
      apply integral_congr_ae
      filter_upwards [hQ] with z hz
      exact dif_pos hz
    rw [hi]
    simp
  change BoundedContinuousFunction.const C c=BoundedContinuousFunction.const C (∫ z,f z ∂Q)
  exact congrArg (BoundedContinuousFunction.const C) (he.symm.trans H)

end MultiplicativeConvolutions.UniformSignedClockCesaro
