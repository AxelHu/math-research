import ConditionalPowers.OriginalFrameStrict
import Mathlib.Tactic
noncomputable section
open Set Function
namespace ConditionalPowers.OriginalChartStrictness
open PhysicalJointRows OriginalAttainedStrictness
variable {X F Y Y':Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Y'] [NormedSpace ℝ Y']
def rk (B:X→L[ℝ]Y) (V:Submodule ℝ X):ℕ:=Module.finrank ℝ (B.comp V.subtypeL).range
omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ F] in
theorem domain (B:F→L[ℝ]Y) (e:X≃L[ℝ]F) (V:Submodule ℝ X):
    testRank B.toLinearMap (V.map e.toLinearEquiv.toLinearMap)=rk (B.comp e.toContinuousLinearMap) V:=by
  have eq:(B.toLinearMap.domRestrict (V.map e.toLinearEquiv.toLinearMap)).range=((B.comp e.toContinuousLinearMap).comp V.subtypeL).range:=by
    ext y;constructor
    · rintro ⟨⟨_,x,hx,rfl⟩,rfl⟩;exact ⟨⟨x,hx⟩,rfl⟩
    · rintro ⟨⟨x,hx⟩,rfl⟩;exact ⟨⟨e x,⟨x,hx,rfl⟩⟩,rfl⟩
  exact congrArg (fun W:Submodule ℝ Y=>Module.finrank ℝ W) eq
omit [FiniteDimensional ℝ X] in
theorem output (B:X→L[ℝ]Y) (V:Submodule ℝ X) (d:Y≃L[ℝ]Y'):
    rk (d.toContinuousLinearMap.comp B) V=rk B V:=by
  have eq:((d.toContinuousLinearMap.comp B).comp V.subtypeL).range=(B.comp V.subtypeL).range.map d.toLinearEquiv.toLinearMap:=by
    ext y;constructor
    · rintro ⟨v,rfl⟩;exact ⟨B v.val,⟨v,rfl⟩,rfl⟩
    · rintro ⟨_,⟨v,rfl⟩,rfl⟩;exact ⟨v,rfl⟩
  exact (congrArg (fun W:Submodule ℝ Y'=>Module.finrank ℝ W) eq).trans (d.toLinearEquiv.finrank_map_eq _)
omit [FiniteDimensional ℝ X] in
/-- The cited minimum formula on the original source, evaluated on the
actual counted subspaces, converts their almost-sure rank inequalities
to all independent-row gains on the chosen Hilbert model. -/
theorem strict {ι:Type*} {k:ℕ} (e:X≃L[ℝ]F) (P:X→L[ℝ]E k) (sur:Surjective P)
    (V:ι→Submodule ℝ X) (whole:ι) (top':V whole=⊤) (h:ι→ℝ) (hw:h whole=0)
    (test:∀ i,i≠whole → (k:ℝ)<rk P (V i)+h i)
    (D:(X→L[ℝ](Fin k→ℝ))→ℝ) (J:(X→L[ℝ](Option (Fin k)→ℝ))→ℝ)
    (lower:∀ B i,D B≤rk B (V i)+h i) (min':∀ B,∃ i,D B=rk B (V i)+h i)
    (minJ:∀ B,∃ i,J B=rk B (V i)+h i):
    D ((EuclideanTailCap.supMap k).comp P)=k ∧
    ∀ (ℓ:F→L[ℝ]ℝ) (w:F),P (e.symm w)=0 → ℓ w≠0 →
      (k:ℝ)<J ((join ((EuclideanTailCap.supMap k).comp (P.comp e.symm.toContinuousLinearMap)) ℓ).comp e.toContinuousLinearMap):=by
  let D':=(EuclideanTailCap.supMap k).comp P
  let Q:=(EuclideanTailCap.supMap k).comp (P.comp e.symm.toContinuousLinearMap)
  let S:=fun i=>(V i).map e.toLinearEquiv.toLinearMap
  have wholeS:S whole=⊤:=by dsimp [S];rw [top',Submodule.map_top,LinearMap.range_eq_top.mpr e.surjective]
  have qs:Surjective Q:=(EuclideanSpace.equiv (Fin k) ℝ).surjective.comp (sur.comp e.symm.surjective)
  have eq:Q.comp e.toContinuousLinearMap=D':=by apply ContinuousLinearMap.ext;intro x;change (EuclideanTailCap.supMap k) (P (e.symm (e x)))=_;rw [e.symm_apply_apply];rfl
  have r (i:ι):testRank Q.toLinearMap (S i)=rk D' (V i):=by rw [domain,eq]
  have rr (i:ι):rk D' (V i)=rk P (V i):=output P (V i) (EuclideanSpace.equiv (Fin k) ℝ)
  have wholeR:rk D' (V whole)=k:=by rw [←r,wholeS,top _ qs];simp
  have good (i:ι) (hi:i≠whole):(k:ℝ)<testRank Q.toLinearMap (S i)+h i:=by rw [r,rr];exact test i hi
  constructor
  · have bd:=lower D' whole;rw [wholeR,hw,add_zero] at bd
    apply le_antisymm bd;obtain ⟨i,hi⟩:=min' D';rw [hi]
    by_cases he:i=whole
    · rw [he,wholeR,hw,add_zero]
    · rw [rr];exact (test i he).le
  · intro ℓ w pk nz
    apply OriginalFrameStrict.gain Q qs S whole wholeS h hw good (fun B=>J (B.comp e.toContinuousLinearMap)) _ ℓ w _ nz
    · intro l;obtain ⟨i,hit⟩:=minJ ((join Q l).comp e.toContinuousLinearMap)
      exact ⟨i,by rw [domain];exact hit⟩
    · change (EuclideanTailCap.supMap k) (P (e.symm w))=0;rw [pk,map_zero]
#print axioms strict
end ConditionalPowers.OriginalChartStrictness
