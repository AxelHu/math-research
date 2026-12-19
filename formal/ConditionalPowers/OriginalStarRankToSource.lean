import ConditionalPowers.OriginalStarRankTests
import ConditionalPowers.Ranks
import Mathlib.Tactic
noncomputable section
open Set Function MeasureTheory
namespace ConditionalPowers.OriginalStarRankToSource
open OriginalChartStrictness PhysicalJointRows
variable {X F Y:Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
/-- On an actually generic star matrix, t>s and positive proper costs suffice: the finite rank test on every indicated source subspace gives the original full output dimension and all independent-row strict inequalities. -/
theorem strict {s:ℕ} {ι:Type*} (e:X≃L[ℝ]F) (P:F→L[ℝ]E s) (J:X→L[ℝ]Y) (V:ι→Submodule ℝ X) (whole:ι) (top':V whole=⊤)
    (h:ι→ℝ) (hw:h whole=0) (pos:∀ i,i≠whole → 0<h i) (t:ℝ) (big:(s:ℝ)<t) (source:∀ i,t≤rk J (V i)+h i)
    (rank:∀ i,rk (P.comp e.toContinuousLinearMap) (V i)=min s (rk J (V i)))
    (dim:(X→L[ℝ](Fin s→ℝ))→ℝ) (joint:(X→L[ℝ](Option (Fin s)→ℝ))→ℝ)
    (low:∀ B i,dim B≤rk B (V i)+h i) (att:∀ B,∃ i,dim B=rk B (V i)+h i) (attJ:∀ B,∃ i,joint B=rk B (V i)+h i):
    Surjective P ∧ dim ((EuclideanTailCap.supMap s).comp (P.comp e.toContinuousLinearMap))=s ∧
      ∀ (ℓ:F→L[ℝ]ℝ) (w:F),P w=0 → ℓ w≠0 → (s:ℝ)<joint ((join ((EuclideanTailCap.supMap s).comp P) ℓ).comp e.toContinuousLinearMap):=by
  let P':=P.comp e.toContinuousLinearMap
  have proper (i) (neq:i≠whole):(s:ℝ)<rk P' (V i)+h i:=by rw [show rk P' (V i)=_ from rank i];exact strict_star (source i) big (pos i neq)
  have full':=source whole
  rw [hw,add_zero] at full'
  have r:=rank whole
  rw [(full_star full' big).1] at r
  have all:P'.range=(P'.comp (V whole).subtypeL).range:=by
    ext y;constructor
    · rintro ⟨x,rfl⟩;exact ⟨⟨x,top' ▸ Submodule.mem_top⟩,rfl⟩
    · rintro ⟨x,rfl⟩;exact ⟨x.val,rfl⟩
  have onto:Surjective P':=by
    apply LinearMap.range_eq_top.mp;apply Submodule.eq_top_of_finrank_eq
    rw [all];simpa using r
  have sur:Surjective P:=fun y=>by obtain ⟨x,hx⟩:=onto y;exact ⟨e x,hx⟩
  obtain ⟨hd,hj⟩:=OriginalChartStrictness.strict e P' onto V whole top' h hw proper dim joint low att attJ
  refine ⟨sur,hd,?_⟩
  have eq:P'.comp e.symm.toContinuousLinearMap=P:=by ext x;simp [P']
  rw [eq] at hj
  intro ℓ w zero nz;apply hj ℓ w _ nz
  simpa [P'] using zero
#print axioms strict
end ConditionalPowers.OriginalStarRankToSource
