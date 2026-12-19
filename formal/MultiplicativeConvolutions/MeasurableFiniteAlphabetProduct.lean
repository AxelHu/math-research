import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Kernel.Basic

/-! A parameterized independent product of finite-alphabet probability
measures is a measurable probability kernel, even on an infinite index
set. This is useful for actual revealed-calendar conditionals. -/
noncomputable section
namespace MultiplicativeConvolutions.MeasurableFiniteAlphabetProduct

open MeasureTheory Set ProbabilityTheory
open scoped Classical ENNReal BigOperators

variable {J Θ : Type*} [MeasurableSpace Θ] {A : J→Type*}
    [∀ j,MeasurableSpace (A j)] [∀ j,MeasurableSingletonClass (A j)] [∀ j,Fintype (A j)]

theorem finite_pi_measurable_apply [Fintype J]
    (M : ∀ j,Θ→Measure (A j)) [∀ j θ, IsProbabilityMeasure (M j θ)]
    (hM : ∀ j,Measurable (M j)) (S : Set (∀ j,A j)) :
    Measurable (fun θ=>Measure.pi (fun j=>M j θ) S) := by
  let T := Finset.univ.filter (fun x : ∀ j,A j=>x∈S)
  have hT : (T : Set (∀ j,A j))=S := by ext x; simp [T]
  have he (θ : Θ) : Measure.pi (fun j=>M j θ) S =
      ∑ x∈T,∏ j, M j θ {x j} := by
    rw [←hT,←sum_measure_singleton]
    exact Finset.sum_congr rfl fun x _=>Measure.pi_singleton _ _
  simp_rw [he]
  exact Finset.measurable_sum _ fun x _=>Finset.measurable_prod _ fun j _=>
    (Measure.measurable_coe (measurableSet_singleton (x j))).comp (hM j)

theorem measurable_infinitePi_finite_alphabet (M : ∀ j,Θ→Measure (A j))
    [∀ j θ,IsProbabilityMeasure (M j θ)] (hM : ∀ j,Measurable (M j)) :
    Measurable (fun θ=>Measure.infinitePi (fun j=>M j θ)) := by
  apply Measure.measurable_of_measurable_coe
  refine MeasurableSpace.induction_on_inter
    (C:=fun T _=>Measurable (fun θ=>Measure.infinitePi (fun j=>M j θ) T))
    (s:=measurableCylinders A) generateFrom_measurableCylinders.symm
    isPiSystem_measurableCylinders (by simp) ?_ ?_ ?_
  · intro T hT
    obtain ⟨S,U,hU,rfl⟩ := (mem_measurableCylinders T).mp hT
    simp_rw [Measure.infinitePi_cylinder _ hU]
    exact finite_pi_measurable_apply (fun j : S=>M j.val) (fun j=>hM j.val) U
  · intro T hT hmeas
    have H (θ : Θ) : (Measure.infinitePi (fun j=>M j θ)) Tᶜ=
        1-(Measure.infinitePi (fun j=>M j θ)) T := by
      rw [measure_compl hT (measure_ne_top _ _),measure_univ]
    simp_rw [H]
    exact measurable_const.sub hmeas
  · intro U hdis hmeas hknown
    simp_rw [measure_iUnion hdis hmeas]
    exact Measurable.ennreal_tsum hknown

def infiniteProductKernel (M : ∀ j,Kernel Θ (A j)) [∀ j,IsMarkovKernel (M j)] :
    Kernel Θ (∀ j,A j) where
  toFun θ := Measure.infinitePi fun j=>M j θ
  measurable' := measurable_infinitePi_finite_alphabet (fun j θ=>M j θ) (fun j=>(M j).measurable)

instance infiniteProductKernel_markov (M : ∀ j,Kernel Θ (A j)) [∀ j,IsMarkovKernel (M j)] :
    IsMarkovKernel (infiniteProductKernel M) := ⟨fun θ=>by
  change IsProbabilityMeasure (Measure.infinitePi (fun j=>M j θ))
  infer_instance⟩

end MultiplicativeConvolutions.MeasurableFiniteAlphabetProduct
