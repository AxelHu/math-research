import ConditionalPowers.InvertibleFrames
import Mathlib.Tactic
noncomputable section
open Set Function
namespace ConditionalPowers.OriginalPinFrameOrbit
open NormalizedWordOperator
variable {I:Type*} [Fintype I] {A T:I→Type*} [∀ i,NormedAddCommGroup (T i)] [∀ i,NormedSpace ℝ (T i)] [∀ i,FiniteDimensional ℝ (T i)]
    {F:Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
/-- The index is the full compact closure of the *actual* stopped
central frames. On this index the conjugated operator is continuous;
only invertibility is taken pointwise. -/
theorem family (e:(∀ i,T i)≃L[ℝ]F) (L:∀ i,A i→T i→L[ℝ]T i) (d:∀ i,A i→ℝ) (pad:∀ i,A i)
    (hL:∀ i a x,‖L i a x‖=Real.exp (-d i a)*‖x‖) {B:ℝ} (hB:0≤B) (hmax:∀ i a,d i a≤B):
    let S:=closure (frames L d pad)
    IsCompact (Set.univ:Set S) ∧ ∃ C:S→F≃L[ℝ]F,Continuous (fun z=>(C z).toContinuousLinearMap) ∧
      ∀ z,(C z).toContinuousLinearMap.comp e.toContinuousLinearMap=e.toContinuousLinearMap.comp z.val:=by
  intro S
  have cp:IsCompact S:=NormalizedWordOperator.compact L d pad hL
  letI:CompactSpace S:=isCompact_iff_compactSpace.mp cp
  let f (z:S): (∀ i,T i)≃L[ℝ](∀ i,T i):=(LinearEquiv.ofBijective z.val.toLinearMap (InvertibleFrames.bijective L d pad hL hB hmax z.val z.property)).toContinuousLinearEquiv
  let C:=fun z:S=>(e.symm.trans (f z)).trans e
  refine ⟨isCompact_univ,C,?_,?_⟩
  · have eq:(fun z=>(C z).toContinuousLinearMap)=(fun z:S=>e.toContinuousLinearMap.comp (z.val.comp e.symm.toContinuousLinearMap)):=by funext z;apply ContinuousLinearMap.ext;intro y;rfl
    rw [eq];exact continuous_const.clm_comp (continuous_subtype_val.clm_comp continuous_const)
  · intro z;apply ContinuousLinearMap.ext;intro x;change e (f z (e.symm (e x)))=e (z.val x);rw [e.symm_apply_apply];rfl
#print axioms family
end ConditionalPowers.OriginalPinFrameOrbit
