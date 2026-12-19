import MultiplicativeConvolutions.WeightedCriterion
import MultiplicativeConvolutions.ProperRankHyperplanes
import MultiplicativeConvolutions.OriginalFullRankLocus
import MultiplicativeConvolutions.OriginalCompactTests

/-! Only top-dimensional and hyperplane rank are needed for the small-ball Fourier and regular-locus steps. The weighted hypothesis genuinely supplies precisely those endpoints. -/
noncomputable section
namespace MultiplicativeConvolutions.WeightedRankEndpoints
open Set MeasureTheory Module Matrix
open MultiplicativeConvolutions.WeightedCriterion MultiplicativeConvolutions.EuclideanKernelProjection
open MultiplicativeConvolutions.CompactProjectionParameters
open MultiplicativeConvolutions.AnalyticActualDifferential
open MultiplicativeConvolutions.TubeRankStability
open scoped Classical
variable {I : Type*} [Fintype I] {q : ℕ} {Ω : Set (I→ℝ)} (hne : Ω.Nonempty)
    (F : (I→ℝ)→Fin q→ℝ) (w : I→ℝ) (hw : ∀ i,w i≤1) (h : Condition hne F w)
include h hw in
theorem dimension_strict (hq : 0<q) : q<Fintype.card I:=by
  obtain ⟨x,_,hx⟩:=rank_attains hne F (⊥ : Submodule ℝ (E I))
  have hz : rankAt F x ⊥=0:=by
    apply Nat.eq_zero_of_le_zero
    exact (LinearMap.finrank_range_le _).trans_eq (finrank_bot ℝ _)
  have hr : maxRank hne F ⊥=0:=hx.symm.trans hz
  have h' := h ⊥ (hr ▸ hq)
  have hb:=L_le_codim w hw (⊥ : Submodule ℝ (E I))
  simp only [hr,Nat.cast_zero,zero_add] at h'
  rw [Submodule.bot_orthogonal_eq_top,finrank_top,finrank_euclideanSpace] at hb
  exact_mod_cast h'.trans_le hb
include h hw in
theorem top_rank : ∃ x∈Ω,rankN (actual F x)=q:=by
  obtain ⟨x,hx,hr⟩:=full_on_codim_one hne F w hw h (⊤ : Submodule ℝ (E I)) (by rw [Submodule.top_orthogonal_eq_bot,finrank_bot];omega)
  refine ⟨x,hx,?_⟩
  simpa only [←restriction_rank,Submodule.starProjection_top,ContinuousLinearMap.comp_id] using
    (show finrank ℝ (LinearMap.range ((actual F x).toLinearMap.domRestrict ⊤))=q from hr)
include h hw in
theorem perpendicular : ∀ v : I→ℝ,∃ z∈Ω,∀ y : Fin q→ℝ,∃ x,v ⬝ᵥ x=0 ∧ fderiv ℝ F z x=y:=by
  intro v
  let L : E I →ₗ[ℝ] ℝ:=∑ i,v i • (LinearMap.proj i).comp coords.toLinearMap
  have he (x) : L x=v ⬝ᵥ coords x:=by simp [L,dotProduct,LinearMap.sum_apply]
  have hd:=L.finrank_range_add_finrank_ker
  have hdim:=L.ker.finrank_add_finrank_orthogonal
  have hle:=L.range.finrank_le
  rw [finrank_self] at hle
  obtain ⟨z,hz,hR⟩:=full_on_codim_one hne F w hw h L.ker (by omega)
  have ht : LinearMap.range ((actual F z).toLinearMap.domRestrict L.ker)=⊤:=Submodule.eq_top_of_finrank_eq
    (by simpa only [finrank_euclideanSpace,Fintype.card_fin] using hR)
  refine ⟨z,hz,fun y=>?_⟩
  obtain ⟨x,hx⟩:=LinearMap.range_eq_top.mp ht (coords.symm y)
  refine ⟨coords x.val,(he _).symm.trans x.property,?_⟩
  change coords.symm (fderiv ℝ F z (coords x.val))=coords.symm y at hx
  exact coords.symm.injective hx
end MultiplicativeConvolutions.WeightedRankEndpoints
