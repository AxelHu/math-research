import MultiplicativeConvolutions.OriginalTypicalDifferential
import MultiplicativeConvolutions.ActualDifferentialRows
/-! The paper's all-subspaces rank hypothesis implies the full rank on every hyperplane required by the sparse-decay lemma. The Euclidean and max-norm coordinate models use the same actual derivative. -/
noncomputable section
namespace MultiplicativeConvolutions.ProperRankHyperplanes
open Set Module Matrix
open MultiplicativeConvolutions.EuclideanKernelProjection MultiplicativeConvolutions.AnalyticActualDifferential
open MultiplicativeConvolutions.ActualDifferentialRows MultiplicativeConvolutions.CoordinateProjectionParameters
open scoped Matrix
variable {I : Type*} [Fintype I] [DecidableEq I] {q : ℕ} (F : (I→ℝ)→Fin q→ℝ)
theorem matrix_agrees (x : I→ℝ) : readMatrix (actual F x)=differentialMatrix F x:=by
  funext j i
  rw [actual_entry,differentialMatrix]
  apply congrArg (fun v=>(fderiv ℝ F x v) j)
  funext k
  by_cases h:k=i <;> simp [Pi.single_apply,h]
omit [DecidableEq I] in
theorem perpendicular_rank {Ω : Set (I→ℝ)} (hk : q<Fintype.card I)
    (hRank : ∀ U : Submodule ℝ (EuclideanSpace ℝ I),∃ x∈Ω,
      finrank ℝ (LinearMap.range ((actual F x).toLinearMap.domRestrict U))=min q (finrank ℝ U)) :
    ∀ w : I→ℝ, ∃ z∈Ω,∀ y : Fin q→ℝ,∃ x,w ⬝ᵥ x=0 ∧ fderiv ℝ F z x=y := by
  intro w
  let L : EuclideanSpace ℝ I →ₗ[ℝ] ℝ:=∑ i,w i • (LinearMap.proj i).comp coords.toLinearMap
  have he (x) : L x=w ⬝ᵥ coords x:=by simp [L,dotProduct,LinearMap.sum_apply]
  have hdim:=L.finrank_range_add_finrank_ker
  rw [finrank_euclideanSpace] at hdim
  have hle:=L.range.finrank_le
  rw [finrank_self] at hle
  have hu : q≤finrank ℝ L.ker:=by omega
  obtain ⟨z,hz,hR⟩:=hRank L.ker
  rw [min_eq_left hu] at hR
  have ht : LinearMap.range ((actual F z).toLinearMap.domRestrict L.ker)=⊤:=Submodule.eq_top_of_finrank_eq
    (by simpa only [finrank_euclideanSpace,Fintype.card_fin] using hR)
  refine ⟨z,hz,?_⟩
  intro y
  obtain ⟨x,hx⟩:=LinearMap.range_eq_top.mp ht (coords.symm y)
  refine ⟨coords x.val,(he _).symm.trans x.property,?_⟩
  change coords.symm (fderiv ℝ F z (coords x.val))=coords.symm y at hx
  exact coords.symm.injective hx
end MultiplicativeConvolutions.ProperRankHyperplanes
