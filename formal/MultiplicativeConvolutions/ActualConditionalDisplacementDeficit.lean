import MultiplicativeConvolutions.DisplacementEntropyDeficit
import MultiplicativeConvolutions.ActualObservationChain
import MultiplicativeConvolutions.ConditionalGridEntropy

/-! The displacement entropy identity and the ambiguity contribution,
for actual measurable observations, not just a probability table. -/
noncomputable section
namespace MultiplicativeConvolutions.ActualConditionalDisplacementDeficit
open MeasureTheory Filter Set ProbabilityTheory
open MultiplicativeConvolutions.FiniteEntropyChain
open MultiplicativeConvolutions.FiniteEntropyConditioning
open MultiplicativeConvolutions.FiniteEntropyRefinement
open MultiplicativeConvolutions.FiniteEntropyCapacity
open MultiplicativeConvolutions.FiniteGridObservationEntropy
open MultiplicativeConvolutions.ActualObservationChain
open MultiplicativeConvolutions.DisplacementEntropyDeficit
open MultiplicativeConvolutions.ConditionalGridEntropy
open scoped Classical BigOperators ENNReal

variable {X A B C : Type*} [MeasurableSpace X] [MeasurableSpace A] [MeasurableSpace B]
  [MeasurableSpace C] [MeasurableSingletonClass A] [MeasurableSingletonClass B]
  [MeasurableSingletonClass C] [Fintype A] [Fintype B] [Fintype C]

theorem actual_conditional_entropy_le_list (Q : Measure X) [IsProbabilityMeasure Q]
    (a : X→A) (b : X→B) (ha : Measurable a) (hb : Measurable b)
    (L : A→Finset B) (N : ℕ) (hL : ∀ c,(L c).card≤N)
    (hSupp : ∀ᵐ x ∂Q,b x∈L (a x)) :
    conditionalEntropy (joint Q a b)≤Real.log N := by
  have hMass : ∑ c,marginal (joint Q a b) c=1 := by
    simp_rw [actual_marginal_fst Q a b ha hb]
    exact obsWeight_sum Q a ha
  apply cond_entropy_le_log_of_lists (joint Q a b) (fun _ _=>ENNReal.toReal_nonneg) hMass L _ hL
  intro c d hd
  have hBad : ∀ᵐ x ∂Q,x∉(fun y=>(a y,b y)) ⁻¹' ({(c,d)}:Set (A×B)) := by
    filter_upwards [hSupp] with x hx h
    have h' : (a x,b x)=(c,d) := h
    exact hd (by simpa only [(Prod.mk.inj h').1,(Prod.mk.inj h').2] using hx)
  have hz : Q ((fun x=>(a x,b x)) ⁻¹' ({(c,d)}:Set (A×B)))=0 := by
    simpa only [not_not] using ae_iff.mp hBad
  change (Q ((fun x=>(a x,b x)) ⁻¹' ({(c,d)}:Set (A×B)))).toReal=0
  rw [hz,ENNReal.toReal_zero]

theorem actual_deficit_after_extra_readout (Q : Measure X) [IsProbabilityMeasure Q]
    (a : X→A) (b : X→B) (c : X→C)
    (ha : Measurable a) (hb : Measurable b) (hc : Measurable c)
    (U L : ℝ) (hUpper : conditionalEntropy (joint Q a b)≤U)
    (hLower : L≤conditionalEntropy (joint Q a c))
    (S : B→Finset C) (N : ℕ) (hS : ∀ b,(S b).card≤N)
    (hSupp : ∀ᵐ x ∂Q,c x∈S (b x)) :
    conditionalEntropy (joint Q (fun x=>(a x,c x)) b)≤U-L+Real.log N := by
  let j (d : A) (e : B) (f : C) := joint Q (fun x=>(a x,b x)) c (d,e) f
  have jA : (fun d e=>marginal (j d) e)=joint Q a b := by
    funext d e
    exact actual_marginal_fst Q (fun x=>(a x,b x)) c (ha.prodMk hb) hc (d,e)
  have jC : (fun d f=>column (j d) f)=joint Q a c := by
    funext d f
    have h := actual_marginal_fst Q (fun x=>(a x,c x)) b (ha.prodMk hc) hb (d,f)
    have he (e : B) : j d e f=joint Q (fun x=>(a x,c x)) b (d,f) e := by
      unfold j joint obsWeight
      apply congrArg (fun S : Set X=>(Q S).toReal)
      ext x
      simp only [mem_preimage,mem_singleton_iff,Prod.mk.injEq]
      tauto
    change (∑ e,j d e f)=obsWeight Q (fun x=>(a x,c x)) (d,f)
    simp only [he]
    exact h
  have jFin : (fun df : A×C=>fun e=>j df.1 e df.2)=joint Q (fun x=>(a x,c x)) b := by
    funext df e
    rcases df with ⟨d,f⟩
    unfold j joint obsWeight
    apply congrArg (fun S : Set X=>(Q S).toReal)
    ext x
    simp only [mem_preimage,mem_singleton_iff,Prod.mk.injEq]
    tauto
  have hThird := actual_conditional_entropy_le_list Q (fun x=>(a x,b x)) c
    (ha.prodMk hb) hc (fun p=>S p.2) N (fun p=>hS p.2) hSupp
  have hDef := conditional_entropy_deficit j (fun _ _ _=>ENNReal.toReal_nonneg) U (Real.log N) L
    (by rwa [jA]) (by rwa [jC]) hThird
  rw [jFin] at hDef
  exact hDef

variable {Θ Ω : Type*} [MeasurableSpace Θ] [MeasurableSpace Ω]

theorem measurable_kernel_conditional_information (κ : Kernel Ω X) [IsMarkovKernel κ]
    (a : Θ×X→A) (b : Θ×X→B) (ha : Measurable a) (hb : Measurable b) :
    Measurable (fun q : Θ×Ω=>conditionalEntropy (joint (κ q.2) (fun x=>a (q.1,x)) (fun x=>b (q.1,x)))) := by
  have hW (d : A) (e : B) : Measurable (fun q : Θ×Ω=>
      joint (κ q.2) (fun x=>a (q.1,x)) (fun x=>b (q.1,x)) d e) :=
    measurable_conditional_obsWeight κ (fun x=>(a x,b x)) (ha.prodMk hb) (d,e)
  have hR (d : A) : Measurable (fun q : Θ×Ω=>marginal
      (joint (κ q.2) (fun x=>a (q.1,x)) (fun x=>b (q.1,x))) d) := by
    unfold marginal
    exact Finset.measurable_sum _ fun e _=>hW d e
  unfold conditionalEntropy entropy entropyTerm FiniteEntropyChain.cond
  exact Finset.measurable_sum _ fun d _=>(hR d).mul (Finset.measurable_sum _ fun e _=>
    ((hW d e).div (hR d)).neg.mul (Real.measurable_log.comp ((hW d e).div (hR d))))

end MultiplicativeConvolutions.ActualConditionalDisplacementDeficit
