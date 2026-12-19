import ConditionalPowers.OriginalAffineRankDimension
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic
noncomputable section
open Set Function
open scoped ENNReal
namespace ConditionalPowers.OriginalOperatorRankDimension
variable {P X Y:Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
/-- Basis-independent affine determinantal preimage bound, measured in
the actual finite dimensional parameter space. -/
theorem bound (D:P→L[ℝ](X→L[ℝ]Y)) (sur:Surjective D) (A:X→L[ℝ]Y) (u:ℕ)
    (hy:u≤Module.finrank ℝ Y) (hx:u≤Module.finrank ℝ X):
    dimH {p:P | Module.finrank ℝ (A+D p).range≤u} ≤
      ((Module.finrank ℝ P-(Module.finrank ℝ Y-u)*(Module.finrank ℝ X-u):ℕ):ℝ≥0∞):=by
  classical
  let bx:=Module.finBasis ℝ X
  let by':=Module.finBasis ℝ Y
  let m:(X→L[ℝ]Y)≃ₗ[ℝ](Fin (Module.finrank ℝ Y)→Fin (Module.finrank ℝ X)→ℝ):=
    LinearMap.toContinuousLinearMap.symm.trans (LinearMap.toMatrix bx by')
  let L:=m.toLinearMap.toContinuousLinearMap
  have rank (T:X→L[ℝ]Y):OriginalDeterminantalDimension.rowRank (L T)=Module.finrank ℝ T.range:=by
    let B:=LinearMap.toMatrix bx by' T.toLinearMap
    change Module.finrank ℝ (Submodule.span ℝ (range B.row))=_
    rw [←B.rank_eq_finrank_span_row,B.rank_eq_finrank_range_toLin by' bx,Matrix.toLin_toMatrix]
  have H:=OriginalAffineRankDimension.bound (L.comp D) (m.surjective.comp sur) (L A) u (by simpa using hy)
    (by simpa only [Module.finrank_pi,Fintype.card_fin] using hx)
  simp only [Module.finrank_pi,Fintype.card_fin] at H
  apply le_trans (dimH_mono ?_) H
  intro p hp
  change OriginalDeterminantalDimension.rowRank (L A+L (D p))≤u
  rw [←map_add,rank];exact hp
#print axioms bound
end ConditionalPowers.OriginalOperatorRankDimension
