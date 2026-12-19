import Mathlib.Probability.Independence.Integration

/-! Zipping two independent families is the product of the individual
two-coordinate laws. This rearranges the actual address/coin product,
not just separate finite-dimensional marginals. -/
noncomputable section
namespace MultiplicativeConvolutions.FiniteProductZip
open Set Finset MeasureTheory MeasureTheory.Measure ProbabilityTheory

theorem map_finite_product_zip {I : Type*} [Fintype I] {X Y : I→Type*}
    [∀ i,MeasurableSpace (X i)] [∀ i,MeasurableSpace (Y i)]
    (μ : ∀ i,Measure (X i)) (ν : ∀ i,Measure (Y i))
    [∀ i,IsProbabilityMeasure (μ i)] [∀ i,IsProbabilityMeasure (ν i)] :
    ((Measure.pi μ).prod (Measure.pi ν)).map
      (fun z : (∀ i,X i)×(∀ i,Y i)=>fun i=>(z.1 i,z.2 i)) =
      Measure.pi (fun i=>(μ i).prod (ν i)) := by
  classical
  let zip (z : (∀ i,X i)×(∀ i,Y i)) (i : I) := (z.1 i,z.2 i)
  have hZip : Measurable zip := measurable_pi_lambda _ (fun i=>
    ((measurable_pi_apply i).comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd))
  change ((Measure.pi μ).prod (Measure.pi ν)).map zip=_
  symm
  apply Measure.pi_eq
  intro T hT
  rw [Measure.map_apply hZip (MeasurableSet.univ_pi hT),Measure.prod_apply (hZip (MeasurableSet.univ_pi hT))]
  let f (i : I) (x : X i) := (ν i) (Prod.mk x ⁻¹' T i)
  have hf (i : I) : Measurable (f i) := measurable_measure_prodMk_left (hT i)
  have hFib (x : ∀ i,X i) :
      (Measure.pi ν) (Prod.mk x ⁻¹' (zip ⁻¹' (Set.univ.pi T)))=∏ i,f i (x i) := by
    have hEq : Prod.mk x ⁻¹' (zip ⁻¹' (Set.univ.pi T))=Set.univ.pi (fun i=>Prod.mk (x i) ⁻¹' T i) := by
      ext y
      simp [zip]
    rw [hEq,Measure.pi_pi]
  simp_rw [hFib]
  have hInd : iIndepFun (fun i (x : ∀ i,X i)=>f i (x i)) (Measure.pi μ) :=
    iIndepFun_pi (fun i=>(hf i).aemeasurable)
  have hM (i : I) : Measurable (fun x : ∀ i,X i=>f i (x i)) :=
    (hf i).comp (measurable_pi_apply i)
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ
    (fun i (x : ∀ i,X i)=>f i (x i)) hInd hM]
  apply Finset.prod_congr rfl
  intro i _
  rw [Measure.prod_apply (hT i)]
  have hm : Measurable (Function.eval i : (∀ j,X j)→X i) := measurable_pi_apply i
  have HH := lintegral_map (μ:=Measure.pi μ) (hf i) hm
  rw [Measure.pi_map_eval] at HH
  simpa [measure_univ] using HH.symm

end MultiplicativeConvolutions.FiniteProductZip
