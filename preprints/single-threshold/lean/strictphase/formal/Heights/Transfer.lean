import Escape.PathLaw

/-! # A common compact transfer limit for an arbitrary state set -/

noncomputable section
open Filter Real Set MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology
namespace Heights
open FlagRecovery.Barrier

section Graph

open scoped BoundedContinuousFunction
variable {S I X : Type*} [Fintype I] [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {P : Chain S I} {A : S → I → C(X,X)}

def transfer (P : Chain S I) (A : S → I → C(X,X))
    (ν : S → ProbabilityMeasure X) (s : S) : ProbabilityMeasure X :=
  Escape.blend Finset.univ (P.p s) (fun i _ ↦ P.nonneg s i)
    (P.total s) (fun i ↦
      (ν (P.move s i)).map (A s i).continuous.measurable.aemeasurable)

lemma transfer_test (P : Chain S I) (A : S → I → C(X,X))
    (ν : S → ProbabilityMeasure X) (s : S) (f : X →ᵇ ℝ) :
    ∫ x, f x ∂(transfer P A ν s : Measure X) =
      ∑ i, P.p s i * ∫ x, f.compContinuous (A s i) x ∂(ν (P.move s i) : Measure X) := by
  rw [transfer,Escape.blend_test]
  refine Finset.sum_congr rfl fun i _ ↦ congrArg (fun a ↦ P.p s i * a) ?_
  exact integral_map (A s i).continuous.measurable.aemeasurable
    f.continuous.measurable.aestronglyMeasurable

lemma transfer_event (P : Chain S I) (A : S → I → C(X,X))
    (ν : S → ProbabilityMeasure X) (s : S) {E : Set X} (he : MeasurableSet E) :
    (transfer P A ν s : Measure X).real E =
      ∑ i, P.p s i * (ν (P.move s i) : Measure X).real (A s i ⁻¹' E) := by
  rw [transfer,Escape.blend_set]
  refine Finset.sum_congr rfl fun i _ ↦ congrArg (fun a ↦ P.p s i * a) ?_
  exact congrArg ENNReal.toReal
    ((ν (P.move s i)).map_apply' (A s i).continuous.measurable.aemeasurable he)

def timeMean (ν : ℕ → S → ProbabilityMeasure X) (n : ℕ) (s : S) :=
  Escape.cesaro (fun k ↦ ν k s) n

lemma boundary (ν : ℕ → S → ProbabilityMeasure X)
    (step : ∀ n, ν (n+1) = transfer P A (ν n)) (s : S) (f : X →ᵇ ℝ) (n : ℕ) :
    (∫ x, f x ∂(transfer P A (timeMean ν n) s : Measure X)) -
      (∫ x, f x ∂(timeMean ν n s : Measure X)) =
    ((n+1:ℕ):ℝ)⁻¹ * (Escape.integralAt (fun k ↦ ν k s) f (n+1) -
      Escape.integralAt (fun k ↦ ν k s) f 0) := by
  have he : (∫ x, f x ∂(transfer P A (timeMean ν n) s : Measure X)) =
      ((n+1:ℕ):ℝ)⁻¹ * ∑ j ∈ Finset.range (n+1),
        ∫ x, f x ∂(transfer P A (ν j) s : Measure X) := by
    simp only [transfer_test,timeMean,Escape.cesaro_test,Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _
  rw [he,timeMean,Escape.cesaro_test,← mul_sub]
  simp only [← step]
  have h := Finset.sum_range_succ' (Escape.integralAt (fun k ↦ ν k s) f) (n+1)
  rw [Finset.sum_range_succ] at h
  congr 1
  let g := Escape.integralAt (fun k ↦ ν k s) f
  change (∑ j ∈ Finset.range (n+1), g (j+1)) - (∑ j ∈ Finset.range (n+1), g j) =
    g (n+1) - g 0
  unfold g
  linarith only [h]

end Graph

section FixedLaw

open scoped BoundedContinuousFunction
variable {S I X : Type*} [Fintype I] [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {P : Chain S I} {A : S → I → C(X,X)}

lemma asymptotic (ν : ℕ → S → ProbabilityMeasure X)
    (step : ∀ n, ν (n+1) = transfer P A (ν n)) (s : S) (f : X →ᵇ ℝ) :
    Tendsto (fun n ↦ (∫ x, f x ∂(transfer P A (timeMean ν n) s : Measure X)) -
      (∫ x, f x ∂(timeMean ν n s : Measure X))) atTop (𝓝 0) := by
  have hc := Escape.inv_size.mul_const (‖f‖+‖f‖)
  rw [zero_mul] at hc
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hc
    (fun n ↦ norm_nonneg _) (fun n ↦ ?_)
  rw [boundary ν step,norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ ((n+1:ℕ):ℝ)⁻¹)]
  exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
    (add_le_add (Escape.integralAt_bound _ _ _) (Escape.integralAt_bound _ _ _))) (by positivity)

variable [CompactSpace X]

/-- The source state space need have neither a topology nor a measurable
structure. One filter is used for all states, including the successors. -/
theorem consistent (P : Chain S I) (A : S → I → C(X,X)) (x : X) :
    ∃ ν : S → ProbabilityMeasure X, ∀ s,
      (transfer P A ν s : Measure X) = (ν s : Measure X) := by
  let v : ℕ → S → ProbabilityMeasure X :=
    Nat.rec (motive := fun _ ↦ S → ProbabilityMeasure X)
      (fun _ ↦ ⟨Measure.dirac x,inferInstance⟩) (fun _ m ↦ transfer P A m)
  have step (n) : v (n+1) = transfer P A (v n) := rfl
  let u := Ultrafilter.of (atTop : Filter ℕ)
  have hu : (u : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have hc (s : S) : ∃ μ : ProbabilityMeasure X,
      Tendsto (fun n ↦ timeMean v n s) (u : Filter ℕ) (𝓝 μ) := by
    obtain ⟨μ,_,hm⟩ := (isCompact_univ (X := ProbabilityMeasure X)).ultrafilter_le_nhds'
      (u.map (fun n ↦ timeMean v n s)) univ_mem
    exact ⟨μ,hm⟩
  choose μ hm using hc
  refine ⟨μ,fun s ↦ ext_of_forall_integral_eq_of_IsFiniteMeasure fun f ↦ ?_⟩
  have conv (t) := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp (hm t)
  have h₁ := (asymptotic v step s f).mono_left hu
  have h₂ : Tendsto (fun n ↦ ∫ z, f z ∂(transfer P A (timeMean v n) s : Measure X))
      (u : Filter ℕ) (𝓝 (∫ z, f z ∂(transfer P A μ s : Measure X))) := by
    simp only [transfer_test]
    exact tendsto_finset_sum _ fun i _ ↦ (conv _ (f.compContinuous (A s i))).const_mul _
  exact sub_eq_zero.mp (tendsto_nhds_unique (h₂.sub (conv s f)) h₁)

end FixedLaw

end Heights
end
