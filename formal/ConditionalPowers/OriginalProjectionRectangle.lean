import ConditionalPowers.OriginalRankNeighborhood
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Tactic
noncomputable section
open Metric Set Filter Function Topology
namespace ConditionalPowers.OriginalProjectionRectangle
variable {A X F Z V:Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
/-- At a maximal-rank source point and an onto chart, construct a compact
rectangle of real differential data. Its rank is constant, but strict
dimension need only be checked on the central compact orbit. Only after
an open window about that orbit is supplied do we shrink the parameter
and source radii, uniformly in the actual stopping frame. -/
theorem localize (a:A) (x:X) (U:Set X) (op:IsOpen U) (inU:x∈U)
    (Q:A→Z→L[ℝ]V) (cq:Continuous Q) (J:X→X→L[ℝ]Z) (cj:ContinuousOn J U)
    (r:ℕ) (maximal:∀ y∈U,Module.finrank ℝ (J y).range≤r)
    (atx:Module.finrank ℝ (J x).range=r) (onto:Surjective ((Q a).comp (J x)))
    (Γ:Set (F→L[ℝ]X)) (frames:IsCompact Γ) (inv:∀ c∈Γ,Surjective c):
    let core:=(fun c:F→L[ℝ]X=>(Q a).comp ((J x).comp c)) '' Γ
    IsCompact core ∧ (∀ P∈core,Surjective P) ∧
    ∃ D:Set (A×(F→L[ℝ]Z)),IsCompact D ∧ (∀ z∈D,Module.finrank ℝ z.2.range=r ∧ Surjective ((Q z.1).comp z.2)) ∧
      ∀ O:Set (F→L[ℝ]V),IsOpen O → core⊆O → ∃ ε:ℝ,0<ε ∧ closedBall x ε⊆U ∧
      ∀ b∈closedBall a ε,∀ y∈closedBall x ε,∀ c∈Γ,
        (b,(J y).comp c)∈D ∧ (Q b).comp ((J y).comp c)∈O:=by
  classical
  intro core
  let H:=fun z:(A×X)×(F→L[ℝ]X)=>(J z.1.2).comp z.2
  let P:=fun z:(A×X)×(F→L[ℝ]X)=>(Q z.1.1).comp (H z)
  have cH (z:(A×X)×(F→L[ℝ]X)) (hp:z.1.2∈U):ContinuousAt H z:=by
    have pr:ContinuousAt (fun t:(A×X)×(F→L[ℝ]X)=>t.1.2) z:=(continuous_snd.comp continuous_fst).continuousAt
    have j:ContinuousAt (fun t:(A×X)×(F→L[ℝ]X)=>J t.1.2) z:=(cj.continuousAt (op.mem_nhds hp)).comp (f:=fun t:(A×X)×(F→L[ℝ]X)=>t.1.2) pr
    exact j.clm_comp continuous_snd.continuousAt
  have cP (z:(A×X)×(F→L[ℝ]X)) (hp:z.1.2∈U):ContinuousAt P z:=
    (cq.comp (continuous_fst.comp continuous_fst)).continuousAt.clm_comp (cH z hp)
  have orank (c:F→L[ℝ]X) (hc:c∈Γ):Surjective (P ((a,x),c)):=onto.comp (inv c hc)
  have rcomp (c:F→L[ℝ]X) (hc:c∈Γ):((J x).comp c).range=(J x).range:=by
    ext z;constructor
    · rintro ⟨v,rfl⟩;exact ⟨c v,rfl⟩
    · rintro ⟨v,rfl⟩;obtain ⟨w,rfl⟩:=inv c hc v;exact ⟨w,rfl⟩
  have cCore:Continuous (fun c:F→L[ℝ]X=>(Q a).comp ((J x).comp c)):=continuous_const.clm_comp (continuous_const.clm_comp continuous_id)
  refine ⟨frames.image cCore,?_,?_⟩
  · rintro _ ⟨c,hc,rfl⟩;exact orank c hc
  let Good:= {z:(A×X)×(F→L[ℝ]X) | z.1.2∈U ∧ r≤Module.finrank ℝ (H z).range ∧ Surjective (P z)}
  have near (c:F→L[ℝ]X) (hc:c∈Γ):Good∈𝓝 ((a,x),c):=by
    have cy:= (continuous_snd.comp (continuous_fst : Continuous (Prod.fst : (A×X)×(F→L[ℝ]X)→A×X))).continuousAt (x:=((a,x),c))
    have rankH:= (cH ((a,x),c) inU).tendsto.eventually (OriginalRankNeighborhood.lower (H ((a,x),c)))
    have rankP:= (cP ((a,x),c) inU).tendsto.eventually (OriginalRankNeighborhood.lower (P ((a,x),c)))
    have hr:Module.finrank ℝ (H ((a,x),c)).range=r:=by change Module.finrank ℝ ((J x).comp c).range=r;rw [rcomp c hc,atx]
    have hp:(P ((a,x),c)).range=⊤:=LinearMap.range_eq_top.mpr (orank c hc)
    filter_upwards [cy.tendsto (op.mem_nhds inU),rankH,rankP] with z hz h1 h2
    refine ⟨hz,hr ▸ h1,LinearMap.range_eq_top.mp ?_⟩
    apply Submodule.eq_top_of_finrank_eq
    rw [hp,finrank_top] at h2
    exact le_antisymm (Submodule.finrank_le _) h2
  obtain ⟨ρ,hρ,within⟩:=OriginalRankNeighborhood.uniform_rectangle a x Γ frames Good near
  obtain ⟨s,hs,hsU⟩:=Metric.mem_nhds_iff.mp (op.mem_nhds inU)
  let R:=min ρ (s/2)
  have hR:0<R:=lt_min hρ (half_pos hs)
  have ru:closedBall x R⊆U:=(closedBall_subset_ball (lt_of_le_of_lt (min_le_right _ _) (by linarith:s/2<s))).trans hsU
  let box:=(closedBall a R×ˢclosedBall x R)×ˢΓ
  have boxC:IsCompact box:=((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).prod frames
  let data:=fun z:(A×X)×(F→L[ℝ]X)=>(z.1.1,H z)
  let D:=data '' box
  have cD:ContinuousOn data box:=fun z hz=>((continuous_fst.comp continuous_fst).continuousAt.prodMk (cH z (ru hz.1.2))).continuousWithinAt
  refine ⟨D,boxC.image_of_continuousOn cD,?_,?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    obtain ⟨hu,rlo,onto'⟩:=within z.1.1 (closedBall_subset_closedBall (min_le_left _ _) hz.1.1) z.1.2 (closedBall_subset_closedBall (min_le_left _ _) hz.1.2) z.2 hz.2
    have incl:(H z).range≤(J z.1.2).range:=by rintro _ ⟨w,rfl⟩;exact ⟨z.2 w,rfl⟩
    exact ⟨le_antisymm ((Submodule.finrank_mono incl).trans (maximal _ hu)) rlo,onto'⟩
  · intro O ho inc
    obtain ⟨δ,hδ,small⟩:=OriginalRankNeighborhood.uniform_rectangle a x Γ frames (P ⁻¹' O) (fun c hc=>
      (cP ((a,x),c) inU).tendsto (ho.mem_nhds (inc ⟨c,hc,rfl⟩)))
    refine ⟨min R δ,lt_min hR hδ,(closedBall_subset_closedBall (min_le_left _ _)).trans ru,?_⟩
    intro b hb y hy c hc
    exact ⟨⟨((b,y),c),⟨⟨closedBall_subset_closedBall (min_le_left _ _) hb,closedBall_subset_closedBall (min_le_left _ _) hy⟩,hc⟩,rfl⟩,
      small b (closedBall_subset_closedBall (min_le_right _ _) hb) y (closedBall_subset_closedBall (min_le_right _ _) hy) c hc⟩
#print axioms localize
end ConditionalPowers.OriginalProjectionRectangle
