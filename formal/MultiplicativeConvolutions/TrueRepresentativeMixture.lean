import MultiplicativeConvolutions.FiberwiseResampling
import MultiplicativeConvolutions.TrueCylinderResampling
import MultiplicativeConvolutions.ActualSpareSeriesSplit
/-! A representative with the true normalized coarse-cylinder law may be sampled jointly with an independent fresh original source. Root-prefix replacement gives exactly the original normalized physical law. -/
noncomputable section
namespace MultiplicativeConvolutions.TrueRepresentativeMixture
open Set MeasureTheory
open MultiplicativeConvolutions.TrueCylinderResampling MultiplicativeConvolutions.FiberwiseResampling
open MultiplicativeConvolutions.RepresentativeDiscard MultiplicativeConvolutions.OriginalLocalCylinderPartition
open MultiplicativeConvolutions.RootClockCylinders MultiplicativeConvolutions.TrueCylinderGeometry
open MultiplicativeConvolutions.CompactSubsystemCoding MultiplicativeConvolutions.CodedCylinderDiameters
open MultiplicativeConvolutions.ActualClockRescaling MultiplicativeConvolutions.ActualRenewalState
open MultiplicativeConvolutions.ActualSpareSeriesSplit MultiplicativeConvolutions.ClockActualWordCut
open MultiplicativeConvolutions.GlobalAnalyticSublevel MultiplicativeConvolutions.BernoulliPrefixLaw
variable {I : Type*} [Fintype I] {m : I→ℕ} {E : I→Set ℝ}
  (C : ∀ i,CodingData (E i) (m i)) (μ : ∀ i,Measure (Fin (m i))) [∀ i,IsProbabilityMeasure (μ i)]
  (b s : ∀ i,Fin (m i)→ℝ) (hAff : ∀ i j z,((C i).S j).map z=b i j+s i j*z)
  {a : ℝ} (ha : 0<a) (hA : ∀ i j,a≤clockDuration (s i) j)
omit [Fintype I] in
theorem same_rootAffine (t : ℝ) (x y : Path m) (he : key s ha hA t x=key s ha hA t y) :
    rootAffine C s ha hA t x=rootAffine C s ha hA t y := by
  funext z i
  have heq:=congrArg List.length (congrFun he i)
  change (prefixList _ _).length=(prefixList _ _).length at heq
  simp only [length_prefixList] at heq
  have hpre:=(key_eq_iff s ha hA t x y).1 he i
  have hs : prefixSlope (s i) (x i) (rootCut s ha hA t x i)=prefixSlope (s i) (y i) (rootCut s ha hA t x i):=
    Finset.prod_congr rfl (fun j hj=>congrArg (s i) (hpre j (Finset.mem_range.mp hj)))
  unfold rootAffine
  rw [←heq,wordMap_same_prefix (C i) _ hpre,hs]
omit [Fintype I] in
include hAff in
theorem jointly_measurable (t : ℝ) : Measurable (fun xy : Path m×(I→ℝ)=>rootAffine C s ha hA t xy.1 xy.2) := by
  apply measurable_pi_lambda;intro i
  have hx:= (measurable_pi_apply i).comp (measurable_fst : Measurable (Prod.fst : Path m×(I→ℝ)→Path m))
  have hcut:=measurable_selected_cut (clockDuration (s i)) ha (hA i) hx (measurable_const (a:=t))
  refine measurable_of_measurable_index hcut (fun n xy=>wordMap (C i).S n (xy.1 i) 0+prefixSlope (s i) (xy.1 i) n*xy.2 i) ?_
  intro n
  change Measurable (fun xy : Path m×(I→ℝ)=>wordMap (C i).S n (xy.1 i) 0+prefixSlope (s i) (xy.1 i) n*xy.2 i)
  simp_rw [prefix_wordMap_zero_sum (C i) (b i) (s i) (hAff i)]
  apply Measurable.add _ (((measurable_prefixSlope _ n).comp hx).mul ((measurable_pi_apply i).comp measurable_snd))
  exact Finset.measurable_sum _ fun j _=>((measurable_prefixSlope _ j).comp hx).mul
    ((measurable_of_finite (b i)).comp ((measurable_pi_apply j).comp hx))
include hAff in
theorem representative_law {t₀ t : ℝ} (ht : t₀≤t) (w : Path m) :
    let A:={y | key s ha hA t₀ y=key s ha hA t₀ w}
    ((condition (pathLaw μ) A).prod (sourceLaw C μ)).map (fun xy=>rootAffine C s ha hA t xy.1 xy.2)=
      (condition (pathLaw μ) A).map (point C) := by
  intro A
  haveI : IsProbabilityMeasure (pathLaw μ):=inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun i=>law (μ i))))
  haveI : IsProbabilityMeasure (sourceLaw C μ):= by rw [←point_law C μ];exact Measure.isProbabilityMeasure_map (point_continuous C).measurable.aemeasurable
  exact original_mixture (pathLaw μ) (sourceLaw C μ) _ (measurable_key s ha hA t) _ (point_continuous C).measurable
    _ (jointly_measurable C b s hAff ha hA t) (same_rootAffine C s ha hA t) (resample_actual_cylinder C μ b s hAff ha hA t)
    A ((measurable_key s ha hA t₀) (measurableSet_singleton _)) (fun x hx y he=>(nested_key s ha hA ht he).trans hx)
end MultiplicativeConvolutions.TrueRepresentativeMixture
