import MultiplicativeConvolutions.ClockAverageCompactFamily
import MultiplicativeConvolutions.ClockContinuousMeanFunctionals
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Every uniform cluster point of actual continuous-time clock
averages is harmonic and has the original stationary mean. -/
noncomputable section
namespace MultiplicativeConvolutions.ClockClusterProperties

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
open MultiplicativeConvolutions.RealClockMarkovAverages
open MultiplicativeConvolutions.ClockAverageStationaryMean
open MultiplicativeConvolutions.ActualClockCesaroDefect
open MultiplicativeConvolutions.CompactClockHarmonic
open MultiplicativeConvolutions.ClockAverageCompactFamily
open MultiplicativeConvolutions.ClockContinuousMeanFunctionals
open scoped Classical BoundedContinuousFunction BigOperators ENNReal
variable {I : Type*} [Fintype I] {n : I→ℕ}
variable (s : ∀ i,Fin (n i)→ℝ) (hs : ∀ i j,0 < |s i j|) {a : ℝ} (ha : 0<a)
  (hA : ∀ i j,a≤clockDuration (s i) j) (μ : ∀ i,Measure (Fin (n i))) [∀ i,IsProbabilityMeasure (μ i)]
  (B : I→ℝ) (hB : ∀ i j,clockDuration (s i) j≤B i)
  (f : clockGroup s→ℝ) (hf : Continuous f) (h0 : ∀ z,0≤f z)
  (M : ℝ) (hM : 0≤M) (hF : ∀ z,f z≤M)

theorem meanLift_avgFamily (Q : Measure (clockGroup s))
    (hQ : ∀ᵐ z ∂Q,z∈clockStateSpace s B) (T : ℝ) :
    meanLift Q (avgFamily s hs ha hA μ B hB f hf h0 M hM hF T) =
      ∫ z,averageReal s ha hA μ (max 1 T) f z ∂Q := by
  unfold meanLift
  apply integral_congr_ae
  filter_upwards [hQ] with z hz
  exact dif_pos hz

theorem cluster_has_stationary_mean
    (p : ∀ i,Fin (n i)→ℝ) (hp : ∀ i j,0≤p i j) (hp1 : ∀ i,∑ j,p i j=1)
    (hμ : ∀ i j,μ i {j}=ENNReal.ofReal (p i j)) (U : Measure (clockGroup s)) [U.IsAddHaarMeasure]
    {L : ℝ} (hL : ∀ i j,clockDuration (s i) j≤L)
    (g : (clockStateSpace s B) →ᵇ ℝ)
    (hg : MapClusterPt g atTop (avgFamily s hs ha hA μ B hB f hf h0 M hM hF)) :
    meanLift (normalized s p U) g=∫ z,f z ∂normalized s p U := by
  let Q := normalized s p U
  letI : IsProbabilityMeasure Q := normalized_probability s p hp hp1 ha hA hL U
  have hCont := meanLift_continuous (C:=clockStateSpace s B) isClosed_closure.measurableSet Q
  have hCl := hg.continuousAt_comp hCont.continuousAt
  apply mapCluster_eq_of_tendsto hCl
  have hEq (T : ℝ) : meanLift Q (avgFamily s hs ha hA μ B hB f hf h0 M hM hF T)=
      ∫ z,f z ∂Q := by
    rw [meanLift_avgFamily s hs ha hA μ B hB f hf h0 M hM hF Q
      (normalized_carried_by_stateSpace s p B hB U)]
    exact averageReal_stationary_mean s ha hA μ hs p hp hp1 hμ
      (zero_lt_one.trans_le (le_max_left _ _)) U hL f hf.measurable h0 hM hF
  simpa only [Function.comp_def,hEq] using
    (tendsto_const_nhds : Tendsto (fun _ : ℝ => ∫ z,f z ∂Q) atTop (𝓝 (∫ z,f z ∂Q)))

variable [∀ i,NeZero (n i)]

theorem cluster_is_harmonic
    (g : (clockStateSpace s B) →ᵇ ℝ)
    (hg : MapClusterPt g atTop (avgFamily s hs ha hA μ B hB f hf h0 M hM hF))
    (v : clockStateSpace s B) (b : ℝ) (hb : 0≤b) :
    expectReal s ha hA μ b (liftObservable _ g) v.val=g v := by
  let C := clockStateSpace s B
  let P := Measure.pi (fun i=>law (μ i))
  let H (x : Path n) := groupAdvance s ha hA b v.val x
  let Q : Measure (clockGroup s) := P.map H
  have hm : Measurable H :=
    (measurable_joint_groupAdvance s hs ha hA).comp (measurable_const.prodMk
      (measurable_const.prodMk measurable_id))
  letI : IsProbabilityMeasure Q := Measure.isProbabilityMeasure_map hm.aemeasurable
  have hME (d : C →ᵇ ℝ) :
      meanLift Q d=expectReal s ha hA μ b (liftObservable C d) v.val := by
    unfold meanLift Q expectReal
    exact integral_map hm.aemeasurable
      (measurable_liftObservable isClosed_closure.measurableSet d d.continuous.measurable).aestronglyMeasurable
  have hQC : ∀ᵐ z ∂Q,z∈C := by
    change ∀ᵐ z ∂P.map H,z∈C
    have hc : MeasurableSet C := isClosed_closure.measurableSet
    exact (ae_map_iff hm.aemeasurable hc).mpr <| Filter.Eventually.of_forall fun x=>
      groupAdvance_preserves_stateSpace s hs ha hA B hB v.val v.property x hb
  let J (d : C →ᵇ ℝ) := meanLift Q d-d v
  have hJ : Continuous J := (meanLift_continuous isClosed_closure.measurableSet Q).sub
    (ContinuousEvalConst.continuous_eval_const v)
  have hCl := hg.continuousAt_comp hJ.continuousAt
  have he : Tendsto (J ∘ avgFamily s hs ha hA μ B hB f hf h0 M hM hF) atTop (𝓝 0) := by
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    have hdiv : Tendsto (fun T : ℝ=>(2*M*b)/T) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    obtain ⟨T₀,hT₀⟩ := Metric.tendsto_atTop.mp hdiv ε hε
    refine ⟨max 1 T₀,fun T hT=>?_⟩
    have ht1 := (le_max_left 1 T₀).trans hT
    have ht0 : 0<T := zero_lt_one.trans_le ht1
    simp only [Function.comp_def,J,Real.dist_eq,sub_zero,max_eq_right ht1,
      meanLift_avgFamily s hs ha hA μ B hB f hf h0 M hM hF Q hQC]
    have hmap (u : ℝ) : (∫ z,averageReal s ha hA μ u f z ∂Q)=
        expectReal s ha hA μ b (averageReal s ha hA μ u f) v.val := by
      unfold Q expectReal
      apply integral_map hm.aemeasurable
      apply Measurable.aestronglyMeasurable
      unfold averageReal
      apply Measurable.div_const
      apply StronglyMeasurable.measurable
      have hSM : StronglyMeasurable (fun q : clockGroup s×ℝ=>
          expectReal s ha hA μ q.2 f q.1) :=
        ((measurable_expectReal s ha hA μ hs f hf.measurable h0).comp
          (measurable_snd.prodMk measurable_fst)).stronglyMeasurable
      exact hSM.integral_prod_right' (ν:=volume.restrict (Icc (0:ℝ) u))
    rw [hmap,show (avgFamily s hs ha hA μ B hB f hf h0 M hM hF T) v =
      averageReal s ha hA μ (max 1 T) f v.val from rfl,max_eq_right ht1]
    refine (clock_average_defect s ha hA μ hs ht0 hb v.val f hf.measurable h0 M hM hF).trans_lt ?_
    have h := hT₀ T ((le_max_right 1 T₀).trans hT)
    rwa [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)] at h
  have hzero := mapCluster_eq_of_tendsto hCl he
  have h': meanLift Q g-g v=0 := hzero
  rw [←hME]
  exact sub_eq_zero.mp h'

end MultiplicativeConvolutions.ClockClusterProperties
