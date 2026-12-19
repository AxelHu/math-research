import MultiplicativeConvolutions.ParametricFiniteInformation
import MultiplicativeConvolutions.StoppedPrefixGridInformation
import MultiplicativeConvolutions.ActualGridEntropyComparison

/-! Two bounded label lists control changes in actual finite
information about the same hidden prefix. -/
noncomputable section
namespace MultiplicativeConvolutions.FiniteInformationTwoLists

open Set Filter MeasureTheory
open MultiplicativeConvolutions.FiniteEntropyChain
open MultiplicativeConvolutions.FiniteEntropyConditioning
open MultiplicativeConvolutions.FiniteGridObservationEntropy
open MultiplicativeConvolutions.ActualObservationChain
open MultiplicativeConvolutions.ActualGridEntropyComparison
open MultiplicativeConvolutions.StoppedPrefixGridInformation
open MultiplicativeConvolutions.ParametricFiniteInformation
open scoped Classical

variable {X A B W : Type*} [MeasurableSpace X]
  [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace W]
  [MeasurableSingletonClass A] [MeasurableSingletonClass B] [MeasurableSingletonClass W]
  [Fintype A] [Fintype B] [Fintype W] (Q : Measure X) [IsProbabilityMeasure Q]

theorem finiteInformation_two_lists (w : X→W) (f : X→A) (g : X→B)
    (hw : Measurable w) (hf : Measurable f) (hg : Measurable g)
    (S : A→Finset B) (T : B→Finset A) {K : ℕ}
    (hS : ∀ᵐ x ∂Q,g x∈S (f x)) (hT : ∀ᵐ x ∂Q,f x∈T (g x))
    (hKS : ∀ a,(S a).card≤K) (hKT : ∀ b,(T b).card≤K) :
    |finiteInformation Q w f-finiteInformation Q w g|≤2*Real.log K := by
  let S' (z : W×A) := (S z.2).image (fun b=>(z.1,b))
  let T' (z : W×B) := (T z.2).image (fun a=>(z.1,a))
  have hS' : ∀ᵐ x ∂Q,(w x,g x)∈S' (w x,f x) :=
    hS.mono (fun x h=>Finset.mem_image.mpr ⟨g x,h,rfl⟩)
  have hT' : ∀ᵐ x ∂Q,(w x,f x)∈T' (w x,g x) :=
    hT.mono (fun x h=>Finset.mem_image.mpr ⟨f x,h,rfl⟩)
  have hPair := actual_entropy_two_lists Q (fun x=>(w x,f x)) (fun x=>(w x,g x))
    (hw.prodMk hf) (hw.prodMk hg) S' T' hS' hT'
    (fun z=>Finset.card_image_le.trans (hKS z.2)) (fun z=>Finset.card_image_le.trans (hKT z.2))
  have hObs := actual_entropy_two_lists Q f g hf hg S T hS hT hKS hKT
  rw [finiteInformation_eq_joint Q w hw f hf,finiteInformation_eq_joint Q w hw g hg]
  exact abs_le.mpr ⟨by linarith only [hPair.2,hObs.1],by linarith only [hPair.1,hObs.2]⟩

end MultiplicativeConvolutions.FiniteInformationTwoLists
