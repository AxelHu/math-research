import MultiplicativeConvolutions.ConditionalGridEntropy
import MultiplicativeConvolutions.StoppedPrefixGridInformation

/-! Joint measurability of finite stop information for a parameterized
pair of real finite observations under the full conditional kernel. -/
noncomputable section
namespace MultiplicativeConvolutions.ParametricFiniteInformation

open MeasureTheory ProbabilityTheory
open MultiplicativeConvolutions.FiniteGridObservationEntropy
open MultiplicativeConvolutions.ConditionalGridEntropy
open MultiplicativeConvolutions.FiniteEntropyChain
open MultiplicativeConvolutions.FiniteEntropyConditioning
open MultiplicativeConvolutions.ActualObservationChain
open MultiplicativeConvolutions.StoppedPrefixGridInformation
open scoped Classical BigOperators

variable {S X Θ A B : Type*} [MeasurableSpace S] [MeasurableSpace X] [MeasurableSpace Θ]
  [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
  [MeasurableSpace B] [MeasurableSingletonClass B] [Fintype B]

theorem finiteInformation_eq_joint (Q : Measure X) [IsProbabilityMeasure Q]
    (U : X→A) (hU : Measurable U) (V : X→B) (hV : Measurable V) :
    finiteInformation Q U V=obsEntropy Q U+obsEntropy Q V-obsEntropy Q (fun x=>(U x,V x)) := by
  have h := entropy_joint_chain (joint Q U V) (fun _ _=>ENNReal.toReal_nonneg)
  have em : marginal (joint Q U V)=obsWeight Q U := funext (actual_marginal_fst Q U V hU hV)
  rw [em] at h
  change obsEntropy Q (fun x=>(U x,V x))=obsEntropy Q U+
    ∑ a,obsWeight Q U a*entropy (FiniteEntropyChain.cond (joint Q U V) a) at h
  unfold finiteInformation conditionalEntropy
  rw [em]
  linarith only [h]

theorem measurable_finiteInformation (κ : Kernel S X) [IsMarkovKernel κ]
    (U : Θ×X→A) (hU : Measurable U) (V : Θ×X→B) (hV : Measurable V) :
    Measurable (fun q : Θ×S=>finiteInformation (κ q.2) (fun x=>U (q.1,x)) (fun x=>V (q.1,x))) := by
  have e (q : Θ×S) := finiteInformation_eq_joint (κ q.2) (fun x=>U (q.1,x))
    (hU.comp (measurable_const.prodMk measurable_id)) (fun x=>V (q.1,x))
    (hV.comp (measurable_const.prodMk measurable_id))
  simp_rw [e]
  exact ((measurable_conditionalGridEntropy κ U hU).add
      (measurable_conditionalGridEntropy κ V hV)).sub
    (measurable_conditionalGridEntropy κ (fun x=>(U x,V x)) (hU.prodMk hV))

end MultiplicativeConvolutions.ParametricFiniteInformation
