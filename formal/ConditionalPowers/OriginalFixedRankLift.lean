import ConditionalPowers.SurjectiveWindow
import ConditionalPowers.CompactKernelFrame
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic
noncomputable section
open Set Function Filter Topology
open scoped Classical
namespace ConditionalPowers.OriginalFixedRankLift
variable {E F:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
/-- Uniform control of right inverses *on the changing image* near a
constant-rank map. No surjectivity onto the ambient target is needed. -/
theorem near (A:E→L[ℝ]F):∃ K:ℝ,0≤K ∧ ∀ᶠ B:E→L[ℝ]F in 𝓝 A,
    Module.finrank ℝ B.toLinearMap.range=Module.finrank ℝ A.toLinearMap.range →
    ∀ y∈B.toLinearMap.range,∃ x,B x=y ∧ ‖x‖≤K*‖y‖:=by
  let V:=A.toLinearMap.range
  letI : CompleteSpace F:=FiniteDimensional.complete ℝ F
  letI : CompleteSpace V:=V.closed_of_finiteDimensional.isComplete.completeSpace_coe
  let Q:=V.orthogonalProjection
  have hsur:Surjective (Q.comp A):=by
    intro v;obtain ⟨x,hx⟩:=v.property;exact ⟨x,by change Q (A x)=v;change A x=(v:F) at hx;rw [hx];exact V.orthogonalProjection_mem_subspace_eq_self v⟩
  obtain ⟨K,hK,H⟩:=SurjectiveWindow.right_inverses (Q.comp A) hsur
  have hc:Continuous (fun B:E→L[ℝ]F=>Q.comp B):=continuous_const.clm_comp continuous_id
  refine ⟨K,hK,?_⟩
  filter_upwards [hc.continuousAt H] with B hb
  intro hd y hy
  obtain ⟨s,hs,hs'⟩:=hb
  let L:=Q.toLinearMap.domRestrict B.toLinearMap.range
  have Hs (v:V):Q (B (s v))=v:=congrArg (fun D:V→L[ℝ]V=>D v) hs
  have ho:Surjective L:=fun v=>⟨⟨B (s v),s v,rfl⟩,Hs v⟩
  have hi:Injective L:=(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mpr ho
  refine ⟨s (Q y),?_,?_⟩
  · have he:L ⟨B (s (Q y)),s (Q y),rfl⟩=L ⟨y,hy⟩:=Hs (Q y)
    exact congrArg Subtype.val (hi he)
  · exact (s.le_opNorm _).trans (mul_le_mul hs' (V.norm_orthogonalProjection_apply_le y) (norm_nonneg _) hK)
theorem compact (S:Set (E→L[ℝ]F)) (hS:IsCompact S) (q:ℕ) (hq:∀ A∈S,Module.finrank ℝ A.toLinearMap.range=q):
    ∃ K:ℝ,0≤K ∧ ∀ A∈S,∀ y∈A.toLinearMap.range,∃ x,A x=y ∧ ‖x‖≤K*‖y‖:=by
  let G:=fun (A:E→L[ℝ]F) (K:ℝ)=>Module.finrank ℝ A.toLinearMap.range=q → ∀ y∈A.toLinearMap.range,∃ x,A x=y ∧ ‖x‖≤K*‖y‖
  obtain ⟨K,hK,O,_,hSO,H⟩:=CompactKernelFrame.local_to_compact S hS G (by
    intro A a b hab ha hr y hy;obtain ⟨x,hx,hn⟩:=ha hr y hy;exact ⟨x,hx,hn.trans (mul_le_mul_of_nonneg_right hab (norm_nonneg _))⟩) (by
    intro A hA;obtain ⟨K,hK,H⟩:=near A;refine ⟨K,hK,?_⟩
    filter_upwards [H] with B hB;intro hd;exact hB (hd.trans (hq A hA).symm))
  exact ⟨K,hK,fun A hA=>H A (hSO hA) (hq A hA)⟩
#print axioms compact
end ConditionalPowers.OriginalFixedRankLift
