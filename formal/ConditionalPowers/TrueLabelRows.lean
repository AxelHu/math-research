import ConditionalPowers.LabelSurprise
import ConditionalPowers.MeasureLabelEntropy
import ConditionalPowers.FreshTransitionRow
import Mathlib.Tactic
noncomputable section
open MeasureTheory Set Finset Real
open scoped Classical
namespace ConditionalPowers.TrueLabelRows
open EntropyFromLabels MeasureLabelEntropy
variable {X V J : Type*} [MeasurableSpace X] [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]
  [Fintype J] [DecidableEq J] [MeasurableSpace J] [MeasurableSingletonClass J]

omit [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J] in
/-- A finite row on its positive original words with the correct
fresh-address atom masses determines the distribution of EVERY label
of the whole word, including collisions. -/
theorem label_eq (μ : Measure X) [IsProbabilityMeasure μ] (f : X→V) (hf : Measurable f)
    (good : V→Prop) (w : Subtype good→ℝ) (hw : ∀ i,w i=μ.real (f ⁻¹' {i.val}))
    (h1 : ∑ i,w i=1) (g : V→J) (j : J) :
    labelMass w (fun i=>g i.val) j=labelProbability μ (g ∘ f) j := by
  classical
  let P := fun z:V=>μ.real (f ⁻¹' {z})
  let S := univ.filter good
  have hsum : ∑ z∈S,P z=1 := by
    rw [sum_subtype (p:=good) S (fun z=>by simp [S]) P]
    simpa only [hw,P] using h1
  have hall := sum_measureReal_preimage_singleton (μ:=μ) (f:=f) univ (fun z _=>hf (measurableSet_singleton z))
  have ht : ∑ z,P z=1 := by simpa [P] using hall
  have hzero (z:V) (hz : z∉S) : P z=0 := by
    have H := sum_sdiff (f:=P) (subset_univ S)
    rw [hsum,ht] at H
    have H' : ∑ z∈univ\S,P z=0 := by linarith
    exact (sum_eq_zero_iff_of_nonneg (fun x _=>show 0≤P x from measureReal_nonneg)).mp H' z
      (mem_sdiff.mpr ⟨mem_univ _,hz⟩)
  let G := fun z:V=>if g z=j then P z else 0
  have hgroup : labelMass w (fun i=>g i.val) j=∑ z,G z := by
    change (∑ i:Subtype good,if g i.val=j then w i else 0)=_
    simp only [hw]
    rw [←sum_subtype (p:=good) S (fun z=>by simp [S]) G]
    exact sum_subset (subset_univ _) (fun z _ hz=>by simp [G,hzero z hz])
  rw [hgroup]
  let Z := univ.filter (fun z=>g z=j)
  have H := sum_measureReal_preimage_singleton (μ:=μ) (f:=f) Z (fun z _=>hf (measurableSet_singleton z))
  have he : f ⁻¹' (↑Z:Set V)=(g ∘ f) ⁻¹' {j} := by ext x;simp [Z]
  rw [he] at H
  simpa only [G,P,labelProbability,Z,sum_filter] using H

omit [MeasurableSpace J] [MeasurableSingletonClass J] in
theorem mean_eq (μ : Measure X) [IsProbabilityMeasure μ] (f : X→V) (hf : Measurable f)
    (good : V→Prop) (w : Subtype good→ℝ) (hw : ∀ i,w i=μ.real (f ⁻¹' {i.val}))
    (h1 : ∑ i,w i=1) (g : V→J) :
    (∑ i,w i*(-log (labelMass w (fun j=>g j.val) (g i.val))))=
      ∑ j,sh (labelProbability μ (g ∘ f) j) := by
  rw [LabelSurprise.conditional_surprise_is_entropy w (fun i=>g i.val)]
  exact sum_congr rfl fun j _=>congrArg sh (label_eq μ f hf good w hw h1 g j)
#print axioms mean_eq
end ConditionalPowers.TrueLabelRows
