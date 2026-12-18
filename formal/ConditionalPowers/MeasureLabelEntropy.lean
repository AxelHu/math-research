import ConditionalPowers.EntropyFromLabels
import Mathlib.MeasureTheory.Measure.Real

/-! Entropy of genuine finite observations of an arbitrary probability
law. The source need not be atomic; all joint probabilities are the
actual measured fibers, including their exact overlaps. -/
noncomputable section
namespace ConditionalPowers.MeasureLabelEntropy
open MeasureTheory Set Finset EntropyFromLabels
variable {X I J : Type*} [MeasurableSpace X] [Fintype I] [Fintype J]
  [MeasurableSpace I] [MeasurableSpace J] [MeasurableSingletonClass I] [MeasurableSingletonClass J]

def labelProbability (μ : Measure X) (f : X→I) (i : I) : ℝ := μ.real (f⁻¹' {i})

theorem sum_measured_fibers (μ : Measure X) [IsFiniteMeasure μ] (f : X→I) (hf : Measurable f)
    (S : Set X) (hS : MeasurableSet S) :
    (∑ i, μ.real (S ∩ (f⁻¹' {i})))=μ.real S := by
  classical
  let U (i : I) : Set X := S ∩ (f⁻¹' {i})
  have hD : Set.PairwiseDisjoint (↑(univ : Finset I)) U := by
    intro i _ j _ hij
    apply Set.disjoint_left.mpr
    intro x hxi hxj
    have e₁ : f x=i := hxi.2
    have e₂ : f x=j := hxj.2
    exact hij (e₁.symm.trans e₂)
  have hM (i : I) : MeasurableSet (U i) := hS.inter (hf (measurableSet_singleton i))
  have e : (⋃ i∈(univ : Finset I), U i)=S := by
    ext x
    constructor
    · simp only [mem_iUnion,Finset.mem_univ]
      rintro ⟨i,_,hi⟩
      exact hi.1
    · intro hx
      simp only [mem_iUnion,Finset.mem_univ]
      exact ⟨f x,trivial,hx,rfl⟩
  change (∑ i, μ.real (U i))=μ.real S
  rw [← measureReal_biUnion_finset hD (fun i _=>hM i) (fun i _=>measure_ne_top _ _),e]

theorem actual_observation_entropy (μ : Measure X) [IsProbabilityMeasure μ]
    (f : X→I) (g : X→J) (hf : Measurable f) (hg : Measurable g)
    (W : I→Finset J) {B : ℝ} (hB : 0<B) (hW : ∀ i,((W i).card:ℝ)≤B)
    (hSupport : ∀ᵐ x ∂μ, g x∈W (f x)) :
    (∑ j,sh (labelProbability μ g j)) ≤ (∑ i,sh (labelProbability μ f i))+Real.log B := by
  let P (i : I) (j : J) := μ.real ((f⁻¹' {i}) ∩ (g⁻¹' {j}))
  have hP (i : I) (j : J) : 0≤P i j := ENNReal.toReal_nonneg
  have hP₁ (i : I) : ∑ j,P i j=labelProbability μ f i :=
    sum_measured_fibers μ g hg _ (hf (measurableSet_singleton i))
  have hP₂ (j : J) : ∑ i,P i j=labelProbability μ g j := by
    simp only [P,labelProbability]
    simpa only [Set.inter_comm] using sum_measured_fibers μ f hf _ (hg (measurableSet_singleton j))
  have hP₀ : ∑ i,∑ j,P i j=1 := by
    simp only [hP₁,labelProbability]
    simpa only [Set.univ_inter,probReal_univ] using sum_measured_fibers μ f hf univ MeasurableSet.univ
  have hSupport' (i : I) (j : J) (h : j∉W i) : P i j=0 := by
    have h0 : μ ((f⁻¹' {i})∩(g⁻¹' {j}))=0 := by
      apply measure_mono_null _ (show μ {x | ¬g x∈W (f x)}=0 from hSupport)
      intro x hx
      have e₁ : f x=i := hx.1
      have e₂ : g x=j := hx.2
      simpa only [mem_setOf_eq,e₁,e₂] using h
    change (μ ((f⁻¹' {i})∩(g⁻¹' {j}))).toReal=0
    rw [h0,ENNReal.toReal_zero]
  simpa only [hP₁,hP₂] using entropy_from_bounded_labels P hP hP₀ W hB hW hSupport'

end ConditionalPowers.MeasureLabelEntropy
