import MultiplicativeConvolutions.FiniteGridObservationEntropy
import MultiplicativeConvolutions.ExactObservationEntropy
import Mathlib.Analysis.Convex.Integral

/-! Shannon entropy of a finite quantization does not decrease when mixing arbitrary translated output laws. This is a genuine product integral over the complementary independent coordinates, not a claim that an infinite-valued shift has finite entropy. -/
noncomputable section
namespace MultiplicativeConvolutions.ContinuousEntropyMixture
open MeasureTheory Set Filter
open MultiplicativeConvolutions.FiniteGridObservationEntropy MultiplicativeConvolutions.FiniteEntropyChain
open MultiplicativeConvolutions.ExactObservationEntropy
open scoped ENNReal
variable {X Y A : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace A]
 [Fintype A] [MeasurableSingletonClass A]
 (P : Measure X) (Q : Measure Y) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
 (g : X×Y→A) (hg : Measurable g)
include hg in
theorem product_entropy_mixture {c : ℝ} (h : ∀ x,c≤obsEntropy Q (fun y=>g (x,y))) :
    c≤obsEntropy (P.prod Q) g:=by
  let f (a : A) (x : X):=Q.real ((fun y=>g (x,y)) ⁻¹' {a})
  have hm (a : A) : Measurable (f a):=(measurable_measure_prodMk_left (ν:=Q) (hg (measurableSet_singleton a))).ennreal_toReal
  have hb (a : A) (x : X) : f a x∈Icc (0:ℝ) 1:=⟨measureReal_nonneg,measureReal_le_one⟩
  have hi (a : A) : Integrable (f a) P:=Integrable.of_bound (hm a).aestronglyMeasurable 1 (Eventually.of_forall (fun x=>by simp only [Real.norm_eq_abs,abs_of_nonneg (hb a x).1];exact (hb a x).2))
  obtain ⟨M,hM⟩:=negMulLog_bounded
  have hgi (a : A) : Integrable (fun x=>Real.negMulLog (f a x)) P:=
    Integrable.of_bound ((Real.continuous_negMulLog.measurable.comp (hm a)).aestronglyMeasurable) M (Eventually.of_forall (fun x=>hM _ (hb a x)))
  have hmass (a : A) : ∫ x,f a x ∂P=obsWeight (P.prod Q) g a:=by
    unfold obsWeight
    rw [Measure.prod_apply (hg (measurableSet_singleton _))]
    apply integral_toReal (measurable_measure_prodMk_left (ν:=Q) (hg (measurableSet_singleton a))).aemeasurable
    exact Eventually.of_forall (fun _=>measure_lt_top _ _)
  have hTerm (z : ℝ) : entropyTerm z=Real.negMulLog z:=rfl
  have hpoint (x : X) : c≤∑ a,Real.negMulLog (f a x):=by simpa only [obsEntropy,entropy,hTerm,f,obsWeight,measureReal_def] using h x
  calc
    c = ∫ _ : X,c ∂P:=by simp
    _ ≤ ∫ x,∑ a,Real.negMulLog (f a x) ∂P:=integral_mono (integrable_const _) (integrable_finset_sum _ (fun a _=>hgi a)) hpoint
    _ = ∑ a, ∫ x,Real.negMulLog (f a x) ∂P:=integral_finset_sum _ (fun a _=>hgi a)
    _ ≤ ∑ a,Real.negMulLog (∫ x,f a x ∂P):=Finset.sum_le_sum (fun a _=>Real.concaveOn_negMulLog.le_map_integral
      Real.continuous_negMulLog.continuousOn isClosed_Ici (Eventually.of_forall (fun x=>(hb a x).1)) (hi a) (hgi a))
    _ = _:=by simp only [hmass,obsEntropy,entropy,hTerm]
end MultiplicativeConvolutions.ContinuousEntropyMixture
