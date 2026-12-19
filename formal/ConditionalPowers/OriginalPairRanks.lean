import ConditionalPowers.OriginalRankNeighborhood
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic
noncomputable section
open Set Filter Function MeasureTheory Topology
namespace ConditionalPowers.OriginalPairRanks
variable {P S X Y Z:Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
theorem opened {A:Type*} [TopologicalSpace A] (W:Set A) (ow:IsOpen W) (J:A→X→L[ℝ]Y) (cj:ContinuousOn J W)
    (p:ℕ→Prop) (inc:∀ n m,n≤m → p n → p m):
    IsOpen {x:A|x∈W ∧ p (Module.finrank ℝ (J x).range)}:=by
  apply isOpen_iff_mem_nhds.mpr;intro x hx
  filter_upwards [ow.mem_nhds hx.1,(cj.continuousAt (ow.mem_nhds hx.1)).tendsto.eventually (OriginalRankNeighborhood.lower (J x))] with y hy le
  exact ⟨hy,inc _ _ le hx.2⟩
/-- Upgrade separate almost-sure rank tests to almost every genuine
parameter-address pair using the Borel rank predicates themselves,
without measurability of a chosen strict witness or of a chosen patch. -/
theorem pairs [TopologicalSpace P] [TopologicalSpace S] [MeasurableSpace P] [MeasurableSpace S]
    [BorelSpace P] [BorelSpace S] [SecondCountableTopologyEither P S]
    {ι:Type*} [Countable ι] (μ:Measure S) [SFinite μ] (ν:Measure P)
    (O:Set S) (op:IsOpen O) (C:P→Z→L[ℝ]Y) (cc:Continuous C) (J:S→X→L[ℝ]Z) (cj:ContinuousOn J O)
    (V:ι→Submodule ℝ X) (whole:ι) (h:ι→ℝ) (r k:ℕ)
    (dim:Module.finrank ℝ Y=k)
    (src:∀ᵐ x ∂μ.restrict O,Module.finrank ℝ (J x).range=r)
    (upper:∀ x∈O,Module.finrank ℝ (J x).range≤r)
    (sect:∀ᵐ a ∂ν,∀ᵐ x ∂μ.restrict O,Surjective ((C a).comp (J x)) ∧ ∀ i,i≠whole →
      (k:ℝ)<Module.finrank ℝ (((C a).comp (J x)).comp (V i).subtypeL).range+h i):
    ∀ᵐ z ∂ν.prod (μ.restrict O),z.2∈O ∧ Module.finrank ℝ (J z.2).range=r ∧
      Surjective ((C z.1).comp (J z.2)) ∧ ∀ i,i≠whole →
      (k:ℝ)<Module.finrank ℝ (((C z.1).comp (J z.2)).comp (V i).subtypeL).range+h i:=by
  let W:Set (P×S):=Prod.snd ⁻¹' O
  have ow:IsOpen W:=op.preimage continuous_snd
  let A:=fun z:P×S=>(C z.1).comp (J z.2)
  have jcont:ContinuousOn (fun z:P×S=>J z.2) W:=cj.comp continuous_snd.continuousOn (fun _ h=>h)
  have cA:ContinuousOn A W:=(cc.comp continuous_fst).continuousOn.clm_comp jcont
  let good:= {z:P×S|z∈W ∧ r≤Module.finrank ℝ (J z.2).range} ∩
      {z:P×S|z∈W ∧ k≤Module.finrank ℝ (A z).range} ∩
      ⋂ i:{i:ι // i≠whole},{z:P×S|z∈W ∧ (k:ℝ)<Module.finrank ℝ ((A z).comp (V i.val).subtypeL).range+h i.val}
  have m:MeasurableSet good:=by
    apply MeasurableSet.inter
    · exact (opened W ow _ jcont _ (fun _ _ le lo=>lo.trans le)).measurableSet.inter
        (opened W ow A cA _ (fun _ _ le lo=>lo.trans le)).measurableSet
    · apply MeasurableSet.iInter;intro i
      exact (opened W ow (fun z=>(A z).comp (V i.val).subtypeL) (cA.clm_comp continuousOn_const) (fun n=>(k:ℝ)<(n:ℝ)+h i.val) (fun _ _ le lo=>lo.trans_le (add_le_add (Nat.cast_le.mpr le) le_rfl))).measurableSet
  have ae:∀ᵐ z ∂ν.prod (μ.restrict O),z∈good:=by
    apply (Measure.ae_prod_mem_iff_ae_ae_mem m).mpr
    filter_upwards [sect] with a ha
    filter_upwards [src,ha,ae_restrict_mem op.measurableSet] with x hr hA hx
    have f:(A (a,x)).range=⊤:=LinearMap.range_eq_top.mpr hA.1
    exact ⟨⟨⟨hx,hr.ge⟩,⟨hx,by rw [f,finrank_top,dim]⟩⟩,mem_iInter.mpr (fun i=>⟨hx,hA.2 _ i.property⟩)⟩
  filter_upwards [ae] with z hz
  have eq:Module.finrank ℝ (A z).range=Module.finrank ℝ Y:=le_antisymm (Submodule.finrank_le _) (dim ▸ hz.1.2.2)
  exact ⟨hz.1.1.1,le_antisymm (upper _ hz.1.1.1) hz.1.1.2,LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq eq),
    fun i hi=>(mem_iInter.mp hz.2 ⟨i,hi⟩).2⟩
#print axioms pairs
end ConditionalPowers.OriginalPairRanks
