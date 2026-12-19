import MultiplicativeConvolutions.UniformSignedClockCesaro
import MultiplicativeConvolutions.CompactClockObservableExtension

/-! Uniform convergence on the compact state space for every
continuous real observable, including signed observables. -/
noncomputable section
namespace MultiplicativeConvolutions.ClockCesaroAllObservables

open Filter MeasureTheory Set Topology
open MultiplicativeConvolutions.ActualClockRescaling
open MultiplicativeConvolutions.ActualRenewalState
open MultiplicativeConvolutions.SignedClockGroup
open MultiplicativeConvolutions.ClockHaarDensity
open MultiplicativeConvolutions.CompactClockStateSpace
open MultiplicativeConvolutions.InvariantCompactClockState
open MultiplicativeConvolutions.JointClockMeasurability
open MultiplicativeConvolutions.BernoulliPrefixLaw
open MultiplicativeConvolutions.AveragedClockCoupling
open MultiplicativeConvolutions.CompactClockHarmonic
open MultiplicativeConvolutions.ClockAverageCompactFamily
open MultiplicativeConvolutions.CompactClockObservableExtension
open MultiplicativeConvolutions.UniformSignedClockCesaro
open scoped Classical BoundedContinuousFunction BigOperators ENNReal
variable {I : Type*} [Fintype I] {n : I→ℕ} [∀ i,NeZero (n i)]

theorem uniform_all_continuous (s : ∀ i,Fin (n i)→ℝ) (hs : ∀ i j,0 < |s i j|)
    {a : ℝ} (ha : 0<a) (hA : ∀ i j,a≤clockDuration (s i) j)
    (μ : ∀ i,Measure (Fin (n i))) [∀ i,IsProbabilityMeasure (μ i)]
    (b : ∀ i,Fin (n i)) (hB : ∀ i j,clockDuration (s i) j≤clockDuration (s i) (b i))
    (p : ∀ i,Fin (n i)→ℝ) (hp : ∀ i j,0<p i j) (hp1 : ∀ i,∑ j,p i j=1)
    (hμ : ∀ i j,μ i {j}=ENNReal.ofReal (p i j)) (U : Measure (clockGroup s)) [U.IsAddHaarMeasure]
    {L : ℝ} (hL : ∀ i j,clockDuration (s i) j≤L)
    (f : (clockStateSpace s (fun i=>clockDuration (s i) (b i))) →ᵇ ℝ) :
    ∀ ε>0,∀ᶠ T in (atTop : Filter ℝ),∀ v : clockStateSpace s (fun i=>clockDuration (s i) (b i)),
      |averageReal s ha hA μ T (liftObservable _ f) v.val-
        ∫ z,liftObservable _ f z ∂normalized s p U|<ε := by
  let B (i : I) := clockDuration (s i) (b i)
  let C := clockStateSpace s B
  let Q := normalized s p U
  letI : IsProbabilityMeasure Q := normalized_probability s p (fun i j=>(hp i j).le) hp1 ha hA hL U
  let g (z : C) := f z+‖f‖
  have hg : Continuous g := f.continuous.add continuous_const
  have hgb (z : C) := abs_le.mp (f.norm_coe_le_norm z)
  obtain ⟨F,hF,h0,hM,hAgree⟩ := compact_observable_extension s B g hg (2*‖f‖)
    (by positivity) (fun z=>by dsimp [g]; linarith [(hgb z).1])
    (fun z=>by dsimp [g]; linarith [(hgb z).2])
  have hInd := uniform_signed_clock_cesaro s hs ha hA μ b hB p hp hp1 hμ U hL F hF h0 _ (by positivity) hM
  have hBound : ∀ z,|liftObservable C f z|≤‖f‖ := fun z=>by
    unfold liftObservable
    split
    · exact f.norm_coe_le_norm _
    · simp
  have hLf : Measurable (liftObservable C f) :=
    measurable_liftObservable isClosed_closure.measurableSet f f.continuous.measurable
  have hIntF : (∫ z,F z ∂Q)=(∫ z,liftObservable C f z ∂Q)+‖f‖ := by
    have hQ := normalized_carried_by_stateSpace s p B hB U
    calc
      _ = ∫ z,liftObservable C f z+‖f‖ ∂Q := by
        apply integral_congr_ae
        filter_upwards [hQ] with z hz
        rw [liftObservable,dif_pos hz]
        exact hAgree ⟨z,hz⟩
      _ = _ := by
        rw [integral_add (Integrable.of_bound hLf.aestronglyMeasurable _ (Eventually.of_forall hBound))
          (integrable_const _)]
        simp [integral_const]
  have hE (t : ℝ) (ht : 0≤t) (v : C) :
      expectReal s ha hA μ t F v.val=expectReal s ha hA μ t (liftObservable C f) v.val+‖f‖ := by
    let P := Measure.pi (fun i=>law (μ i))
    let H (x : Path n) := groupAdvance s ha hA t v.val x
    have hm : Measurable H := (measurable_joint_groupAdvance s hs ha hA).comp
      (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    unfold expectReal
    change (∫ x,F (H x) ∂P)=(∫ x,liftObservable C f (H x) ∂P)+‖f‖
    calc
      _ = ∫ x,liftObservable C f (H x)+‖f‖ ∂P := by
        apply integral_congr_ae
        apply Eventually.of_forall
        intro x
        have hx := groupAdvance_preserves_stateSpace s hs ha hA B hB v.val v.property x ht
        change F (H x)=(if h : H x∈C then f ⟨H x,h⟩ else 0)+‖f‖
        have hX : H x∈C := hx
        rw [dif_pos hX]
        exact hAgree ⟨H x,hX⟩
      _ = _ := by
        have hi : Integrable (fun x:Path n=>liftObservable C f (H x)) P :=
          Integrable.of_bound (hLf.comp hm).aestronglyMeasurable _ (Eventually.of_forall fun x=>hBound (H x))
        rw [integral_add hi (integrable_const _)]
        simp [integral_const]
  have hAvg {T : ℝ} (hT : 0<T) (v : C) :
      averageReal s ha hA μ T F v.val=averageReal s ha hA μ T (liftObservable C f) v.val+‖f‖ := by
    let R := volume.restrict (Icc (0:ℝ) T)
    have hR : volume (Icc (0:ℝ) T)≠⊤ := by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
    letI : IsFiniteMeasure R := isFiniteMeasure_restrict.mpr hR
    have hr : Measurable (fun t : ℝ=>expectReal s ha hA μ t (liftObservable C f) v.val) := by
      unfold expectReal
      have hJ : Measurable (fun q : ℝ×Path n=>liftObservable C f (groupAdvance s ha hA q.1 v.val q.2)) :=
        hLf.comp ((measurable_joint_groupAdvance s hs ha hA).comp (measurable_fst.prodMk
          (measurable_const.prodMk measurable_snd)))
      exact hJ.stronglyMeasurable.integral_prod_right'.measurable
    have hAb (t : ℝ) : |expectReal s ha hA μ t (liftObservable C f) v.val|≤‖f‖ := by
      unfold expectReal
      apply abs_integral_le_integral_abs.trans
      have hm : Measurable (fun x : Path n=>
          liftObservable C f (groupAdvance s ha hA t v.val x)) :=
        hLf.comp ((measurable_joint_groupAdvance s hs ha hA).comp (measurable_const.prodMk
          (measurable_const.prodMk measurable_id)))
      have hI : Integrable (fun x : Path n=>
          liftObservable C f (groupAdvance s ha hA t v.val x)) (Measure.pi (fun i=>law (μ i))) :=
        Integrable.of_bound hm.aestronglyMeasurable ‖f‖
          (Filter.Eventually.of_forall fun x=>hBound (groupAdvance s ha hA t v.val x))
      exact (integral_mono_ae hI.abs (integrable_const _) (Eventually.of_forall fun _=>hBound _)).trans_eq
        (by simp [integral_const])
    have he : (∫ t,expectReal s ha hA μ t F v.val ∂R)=
        ∫ t,expectReal s ha hA μ t (liftObservable C f) v.val+‖f‖ ∂R := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Icc (a:=(0:ℝ)) (b:=T))] with t ht
      exact hE t ht.1 v
    unfold averageReal
    change (∫ t,expectReal s ha hA μ t F v.val ∂R)/T = _
    rw [he,integral_add (Integrable.of_bound hr.aestronglyMeasurable _ (Eventually.of_forall hAb))
      (integrable_const _),integral_const,add_div]
    congr 1
    change ((R univ).toReal*‖f‖)/T=_
    rw [Measure.restrict_apply_univ,Real.volume_Icc,sub_zero,ENNReal.toReal_ofReal hT.le,mul_comm T,
      mul_div_cancel_right₀ _ hT.ne']
  intro ε hε
  have hc : ∀ᶠ T in (atTop : Filter ℝ), dist (avgFamily s hs ha hA μ B hB F hF h0 _ (by positivity) hM T)
      (BoundedContinuousFunction.const C (∫ z,F z ∂Q))<ε :=
    hInd.eventually (Metric.ball_mem_nhds _ hε)
  filter_upwards [hc,eventually_ge_atTop (1:ℝ)] with T ht ht1 v
  have hm := (BoundedContinuousFunction.dist_coe_le_dist v).trans_lt ht
  change |(avgFamily s hs ha hA μ B hB F hF h0 _ (by positivity) hM T) v-(∫ z,F z ∂Q)|<ε at hm
  rw [avgFamily_apply,max_eq_right ht1,hAvg (zero_lt_one.trans_le ht1),hIntF,add_sub_add_right_eq_sub] at hm
  exact hm

end MultiplicativeConvolutions.ClockCesaroAllObservables
