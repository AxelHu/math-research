import MultiplicativeConvolutions.FiniteGridObservationEntropy
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! The mean negative log mass of the realized finite label is
exactly the finite entropy, including the convention on null labels. -/
noncomputable section
namespace MultiplicativeConvolutions.FiniteLabelSurprisal

open Set Filter MeasureTheory ProbabilityTheory
open MultiplicativeConvolutions.FiniteGridObservationEntropy
open MultiplicativeConvolutions.FiniteEntropyChain
open scoped Classical BigOperators

variable {X A : Type*} [MeasurableSpace X] [MeasurableSpace A]
  [MeasurableSingletonClass A] [Fintype A] (Q : Measure X) [IsProbabilityMeasure Q]
  (l : X→A)

def labelSurprisal (x : X) : ℝ := -Real.log (obsWeight Q l (l x))

omit [IsProbabilityMeasure Q] in
theorem measurable_labelSurprisal (hL : Measurable l) : Measurable (labelSurprisal Q l) :=
  (measurable_of_countable (fun a=>-Real.log (obsWeight Q l a))).comp hL

theorem integral_labelSurprisal (hL : Measurable l) :
    (∫ x,labelSurprisal Q l x ∂Q)=obsEntropy Q l := by
  let R := Q.map l
  haveI : IsProbabilityMeasure R := Measure.isProbabilityMeasure_map hL.aemeasurable
  let f (a : A) := -Real.log (obsWeight Q l a)
  have hI : Integrable f R := by
    apply Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable
    exact Eventually.of_forall (fun a=>Finset.single_le_sum (fun b _=>norm_nonneg (f b)) (Finset.mem_univ a))
  change (∫ x,f (l x) ∂Q)=obsEntropy Q l
  rw [←integral_map hL.aemeasurable hI.aestronglyMeasurable,integral_fintype hI]
  unfold obsEntropy entropy
  apply Finset.sum_congr rfl
  intro a _
  have h : R.real {a}=obsWeight Q l a := by
    unfold R Measure.real obsWeight
    rw [Measure.map_apply hL (measurableSet_singleton _)]
  rw [h,smul_eq_mul]
  unfold f entropyTerm
  ring

end MultiplicativeConvolutions.FiniteLabelSurprisal
