import ConditionalPowers.OriginalStarRankToSource
import ConditionalPowers.OriginalStarPatchMotion
import Mathlib.Tactic
noncomputable section
open Set MeasureTheory Function
namespace ConditionalPowers.OriginalSingleStarGeneric
open OriginalStarMotion OriginalStarRows OriginalStarPatchMotion OriginalChartStrictness PhysicalJointRows
variable {X E Y:Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
/-- For a fixed generic centre all of the star tests hold simultaneously for its true independent pin laws. No surjectivity, full dimension, new-row gain or differential motion at the pins is assumed. -/
theorem generic {n:ℕ} {ι:Type*} [Countable ι] (μ:Fin (n+1)→Measure X) [∀ i,IsFiniteMeasure (μ i)] (U:Fin (n+1)→Set X)
    (op:∀ i,IsOpen (U i)) (ne:∀ i,(U i).Nonempty) (null:∀ i,OriginalPinProductNull.familyNull (μ i) (U i))
    (R:Fin (n+1)→X→E→L[ℝ]ℝ) (an:∀ i,AnalyticOnNhd ℝ (R i) (U i)) (J:E→L[ℝ]Y)
    (V:ι→Submodule ℝ E) (whole:ι) (top':V whole=⊤) (h:ι→ℝ) (hw:h whole=0) (pos:∀ i,i≠whole → 0<h i)
    (t:ℝ) (big:((n+1:ℕ):ℝ)<t) (source:∀ i,t≤rk J (V i)+h i)
    (sub:∀ i x,x∈U i → (R i x).toLinearMap∈J.toLinearMap.dualMap.range)
    (span:∀ i,∀ B:Set X,IsOpen B → B.Nonempty → B⊆U i → J.toLinearMap.dualMap.range≤Submodule.span ℝ {v|∃ x∈B,∃ y∈B,v=(R i x).toLinearMap-(R i y).toLinearMap})
    (dim:(E→L[ℝ](Fin (n+1)→ℝ))→ℝ) (joint:(E→L[ℝ](Option (Fin (n+1))→ℝ))→ℝ)
    (lo:∀ B i,dim B≤rk B (V i)+h i) (att:∀ B,∃ i,dim B=rk B (V i)+h i) (attJ:∀ B,∃ i,joint B=rk B (V i)+h i):
    let P:=fun a:Fin (n+1)→X=>pack (n+1) (fun j=>R j (a j))
    ∀ᵐ a ∂(Measure.pi μ).restrict (univ.pi U),Surjective (P a) ∧
      dim ((EuclideanTailCap.supMap (n+1)).comp (P a))=n+1 ∧
      (∀ (ℓ:E→L[ℝ]ℝ) (w:E),P a w=0 → ℓ w≠0 → ((n+1:ℕ):ℝ)<joint (join ((EuclideanTailCap.supMap (n+1)).comp (P a)) ℓ)) ∧
      ∀ i:Fin (n+1),∃ z:Fin (n+1)→X,row (fderiv ℝ P a z) i∉(P a).toLinearMap.dualMap.range ∧ ∀ j:Fin (n+1),j≠i → row (fderiv ℝ P a z) j=0:=by
  classical
  intro P
  let L:(Module.Dual ℝ E)≃ₗ[ℝ](E→L[ℝ]ℝ):=LinearMap.toContinuousLinearMap
  let W:=J.toLinearMap.dualMap.range.map L.toLinearMap
  have hW:Module.finrank ℝ W=Module.finrank ℝ J.range:=(L.finrank_map_eq _).trans (LinearMap.finrank_range_dualMap_eq_finrank_range _)
  have rangetop:(J.comp (V whole).subtypeL).range=J.range:=by
    ext y;constructor
    · rintro ⟨x,rfl⟩;exact ⟨x.val,rfl⟩
    · rintro ⟨x,rfl⟩;exact ⟨⟨x,top' ▸ Submodule.mem_top⟩,rfl⟩
  have hdim:t≤Module.finrank ℝ J.range:=by
    have ss:=source whole;rw [hw,add_zero] at ss;change t≤Module.finrank ℝ (J.comp (V whole).subtypeL).range at ss;rwa [rangetop] at ss
  have many:n+2≤Module.finrank ℝ W:=by rw [hW];exact (full_star hdim big).2
  have sp (i:Fin (n+1)) (B:Set X) (o:IsOpen B) (b:B.Nonempty) (inc:B⊆U i):W≤Submodule.span ℝ {v|∃ x∈B,∃ y∈B,v=R i x-R i y}:=by
    apply (Submodule.map_mono (span i B o b inc) (f:=L.toLinearMap)).trans
    rw [Submodule.map_span];apply Submodule.span_mono
    rintro _ ⟨_,⟨x,hx,y,hy,rfl⟩,rfl⟩;exact ⟨x,hx,y,hy,rfl⟩
  have rank:=OriginalStarRankTests.simultaneous μ U op ne null R an J V sub (fun i=>span i (U i) (op i) (ne i) Subset.rfl)
  have motion:=OriginalStarPatchMotion.actual μ U op ne null R an W many sp
  filter_upwards [rank,motion] with a ha hm
  obtain ⟨sur,fd,new⟩:=OriginalStarRankToSource.strict (ContinuousLinearEquiv.refl ℝ E) (P a) J V whole top' h hw pos t big source ha dim joint lo att attJ
  refine ⟨sur,?_,?_,hm⟩
  · simpa using fd
  · simpa using new
#print axioms generic
end ConditionalPowers.OriginalSingleStarGeneric
