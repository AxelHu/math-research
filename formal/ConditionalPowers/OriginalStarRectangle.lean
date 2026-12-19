import ConditionalPowers.OriginalPinOpenMotion
import ConditionalPowers.OriginalPinSeparatedRows
import Mathlib.Tactic
noncomputable section
open Set Filter Function Metric
open scoped Topology
namespace ConditionalPowers.OriginalStarRectangle
open OriginalStarMotion OriginalStarRows
variable {X T E Γ:Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace Γ] [CompactSpace Γ]
/-- Construct the compact transverse pin-centre chart before the physical tube radius/exponent is chosen. Then shrink both variables uniformly over the entire compact stopped-frame family after the open physical band is known. -/
theorem localize {s:ℕ} (a:Fin s→T) (x:X) (U:Set ((Fin s→T)×X)) (op:IsOpen U) (mem:(a,x)∈U)
    (P:((Fin s→T)×X)→E→L[ℝ]V s) (D:((Fin s→T)×X)→(Fin s→T)→L[ℝ](E→L[ℝ]V s))
    (hp:ContinuousOn P U) (hd:ContinuousOn D U) (onto:Surjective (P (a,x)))
    (structural:∀ z∈U,∀ i j:Fin s,∀ u:Fin s→T,row (D z (Pi.single i (u i))) j=if j=i then row (D z u) j else 0)
    (mot:∀ i:Fin s,∃ u:Fin s→T,row (D (a,x) u) i∉(P (a,x)).toLinearMap.dualMap.range)
    (C:Γ→E≃L[ℝ]E) (hc:Continuous (fun b=>(C b).toContinuousLinearMap)):
    let core:=range (fun b=> (P (a,x)).comp (C b).toContinuousLinearMap)
    IsCompact core ∧ (∀ Q∈core,Surjective Q) ∧ ∃ ρ:ℝ,0<ρ ∧
      let K:=(closedBall a ρ×ˢclosedBall x ρ)×ˢ(univ:Set Γ)
      IsCompact K ∧ (∀ z∈K,z.1∈U ∧ Surjective (P z.1) ∧ ∀ i:Fin s,∃ u:Fin s→T,
        row (D z.1 u) i∉(P z.1).toLinearMap.dualMap.range ∧ ∀ j:Fin s,j≠i → row (D z.1 u) j=0) ∧
      ∀ O:Set (E→L[ℝ]V s),IsOpen O → core⊆O → ∃ ε:ℝ,0<ε ∧ ε≤ρ ∧
        ∀ b∈closedBall a ε,∀ y∈closedBall x ε,∀ w:Γ,((b,y),w)∈K ∧ (P (b,y)).comp (C w).toContinuousLinearMap∈O:=by
  classical
  intro core
  have ccore:Continuous (fun b:Γ=>(P (a,x)).comp (C b).toContinuousLinearMap):=continuous_const.clm_comp hc
  refine ⟨isCompact_range ccore,?_,?_⟩
  · rintro _ ⟨w,rfl⟩;exact onto.comp (C w).surjective
  have cp:=hp.continuousAt (op.mem_nhds mem)
  have cd:=hd.continuousAt (op.mem_nhds mem)
  have near:=OriginalPinOpenMotion.patch P D (a,x) cp cd onto (Filter.mem_of_superset (op.mem_nhds mem) (fun t ht=>structural t ht)) mot
  obtain ⟨r,hr,ball'⟩:=Metric.mem_nhds_iff.mp (inter_mem (op.mem_nhds mem) near)
  let ρ:=r/2
  have pos:0<ρ:=half_pos hr
  refine ⟨ρ,pos,((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).prod isCompact_univ,?_,?_⟩
  · rintro ⟨⟨b,y⟩,w⟩ hh
    apply ball'
    rw [←ball_prod_same]
    exact ⟨closedBall_subset_ball (by linarith:r/2<r) hh.1.1,closedBall_subset_ball (by linarith:r/2<r) hh.1.2⟩
  · intro O o inc
    let g:=fun z:((Fin s→T)×X)×Γ=>(P z.1).comp (C z.2).toContinuousLinearMap
    have cont (w:Γ):ContinuousAt g ((a,x),w):=(cp.comp (f:=fun z:((Fin s→T)×X)×Γ=>z.1) continuous_fst.continuousAt).clm_comp ((hc.comp continuous_snd).continuousAt)
    obtain ⟨δ,dpos,small⟩:=OriginalRankNeighborhood.uniform_rectangle a x (univ:Set Γ) isCompact_univ (g ⁻¹' O)
      (fun w _=>(cont w).tendsto (o.mem_nhds (inc ⟨w,rfl⟩)))
    refine ⟨min ρ δ,lt_min pos dpos,min_le_left _ _,?_⟩
    intro b hb y hy w
    exact ⟨⟨⟨closedBall_subset_closedBall (min_le_left _ _) hb,closedBall_subset_closedBall (min_le_left _ _) hy⟩,mem_univ w⟩,
      small _ (closedBall_subset_closedBall (min_le_right _ _) hb) _ (closedBall_subset_closedBall (min_le_right _ _) hy) w (mem_univ w)⟩
#print axioms localize
end ConditionalPowers.OriginalStarRectangle
