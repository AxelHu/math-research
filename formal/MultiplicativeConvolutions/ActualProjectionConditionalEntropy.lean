import MultiplicativeConvolutions.ActualObservationChain
import MultiplicativeConvolutions.FiniteGridObservationEntropy

/-! The finite Shannon inequalities applied to actual joint observations:
point probabilities, their marginals, and the conditional law on a
finite observation fiber, including zero-probability fibers. -/
noncomputable section
namespace MultiplicativeConvolutions.ActualProjectionConditionalEntropy

open Filter MeasureTheory Set
open MultiplicativeConvolutions.FiniteEntropyChain
open MultiplicativeConvolutions.FiniteEntropyComparison
open MultiplicativeConvolutions.FiniteEntropyConditioning
open MultiplicativeConvolutions.FiniteCoarseFineEntropy
open MultiplicativeConvolutions.FiniteGridObservationEntropy
open MultiplicativeConvolutions.ActualObservationChain
open MultiplicativeConvolutions.FiniteEntropyRefinement
open scoped Classical ENNReal BigOperators
variable {X A B W : Type*} [MeasurableSpace X] [MeasurableSpace A] [MeasurableSpace B]
  [MeasurableSpace W] [MeasurableSingletonClass A] [MeasurableSingletonClass B]
  [MeasurableSingletonClass W] [Fintype A] [Fintype B] [Fintype W]

theorem actual_conditional_labels_compare (Q : Measure X) [IsProbabilityMeasure Q]
    (w : X→W) (f : X→A) (g : X→B)
    (hw : Measurable w) (hf : Measurable f) (hg : Measurable g)
    : conditionalEntropy (joint Q f g)≥
      conditionalEntropy (joint Q w g)-conditionalEntropy (joint Q w f) := by
  let j (u : W) (a : A) (b : B) := obsWeight Q (fun x=>(w x,(f x,g x))) (u,(a,b))
  have h1 : (fun u a=>marginal (j u) a)=joint Q w f := by
    funext u a
    let L := fun x=>(w x,f x)
    have h := actual_marginal_fst Q L g (hw.prodMk hf) hg (u,a)
    convert h using 1
    unfold marginal j joint obsWeight
    congr 1
    funext b
    congr 2
    ext x
    simp [L]; tauto
  have h2 : coarseFine j=joint Q f g := by
    funext a b
    let L := fun x=>(f x,g x)
    have h := actual_marginal_snd Q w L hw (hf.prodMk hg) (a,b)
    exact h
  have h3 : (fun u b=>column (j u) b)=joint Q w g := by
    funext u b
    let L := fun x=>(w x,g x)
    have h := actual_marginal_fst Q L f (hw.prodMk hg) hf (u,b)
    convert h using 1
    unfold column marginal j joint obsWeight
    congr 1
    funext a
    congr 2
    ext x
    simp [L]; tauto

  have hD := conditioning_on_extra_reduces (fun a u b=>j u a b)
    (fun _ _ _=>ENNReal.toReal_nonneg)
  change conditionalEntropy (fun au : A×W=>fun b=>j au.2 au.1 b)≤conditionalEntropy (coarseFine j) at hD
  rw [←conditioned_pair_flip j,h2] at hD
  have hT := fine_given_prefix_le_coarse_plus_refined j (fun _ _ _=>ENNReal.toReal_nonneg)
  rw [h1,h3] at hT
  linarith only [hD,hT]

end MultiplicativeConvolutions.ActualProjectionConditionalEntropy
