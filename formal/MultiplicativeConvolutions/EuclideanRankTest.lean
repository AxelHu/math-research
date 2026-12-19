import MultiplicativeConvolutions.AnalyticRestrictionTest
import MultiplicativeConvolutions.CoordinateProjectionParameters
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! The rank-defect test on actual Euclidean operators is a polynomial in
linear coordinate functionals. It is uniformly Lipschitz on bounded balls. -/
noncomputable section
namespace MultiplicativeConvolutions.EuclideanRankTest
open Set Module Matrix
open scoped Classical BigOperators Matrix
open MultiplicativeConvolutions.AnalyticRestrictionTest
open MultiplicativeConvolutions.CoordinateProjectionParameters
open MultiplicativeConvolutions.EuclideanKernelProjection
open MultiplicativeConvolutions.CompactProjectionParameters
variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]

def readLinear : (EuclideanSpace ℝ I→L[ℝ]EuclideanSpace ℝ J)→ₗ[ℝ](J→I→ℝ) where
  toFun := readMatrix
  map_add' T S := by
    funext j i
    change coords ((T+S) (coords.symm (Pi.single i 1))) j=_
    rw [ContinuousLinearMap.add_apply,map_add]
    rfl
  map_smul' r T := by
    funext j i
    change coords ((r • T) (coords.symm (Pi.single i 1))) j=_
    rw [ContinuousLinearMap.smul_apply,map_smul]
    rfl

theorem read_comp (T : EuclideanSpace ℝ J→L[ℝ]EuclideanSpace ℝ K)
    (S : EuclideanSpace ℝ I→L[ℝ]EuclideanSpace ℝ J) :
    Matrix.of (readMatrix (T.comp S))=(Matrix.of (readMatrix T))*(Matrix.of (readMatrix S)) := by
  let f : (J→ℝ)→ₗ[ℝ](K→ℝ) := coords.toLinearMap.comp (T.toLinearMap.comp coords.symm.toLinearMap)
  let g : (I→ℝ)→ₗ[ℝ](J→ℝ) := coords.toLinearMap.comp (S.toLinearMap.comp coords.symm.toLinearMap)
  let h : (I→ℝ)→ₗ[ℝ](K→ℝ) := coords.toLinearMap.comp ((T.comp S).toLinearMap.comp coords.symm.toLinearMap)
  change LinearMap.toMatrix' h=LinearMap.toMatrix' f * LinearMap.toMatrix' g
  rw [←LinearMap.toMatrix'_comp]
  apply congrArg LinearMap.toMatrix'
  apply LinearMap.ext
  intro x
  funext i
  change coords (T (S (coords.symm x))) i=coords (T (coords.symm (coords (S (coords.symm x))))) i
  rw [LinearEquiv.symm_apply_apply]

def opTest (l : ℕ) (T : EuclideanSpace ℝ I→L[ℝ]EuclideanSpace ℝ J) := test l (readMatrix T)

theorem opTest_zero_iff (l : ℕ) (T : EuclideanSpace ℝ I→L[ℝ]EuclideanSpace ℝ J) :
    opTest l T=0 ↔ rankN T≤l := by
  rw [opTest,test_zero_iff,←rank_readMatrix T]
  rfl

theorem opTest_lipschitz (l : ℕ) (R : ℝ) :
    ∃ L : ℝ,0≤L ∧ ∀ T S : EuclideanSpace ℝ I→L[ℝ]EuclideanSpace ℝ J,‖T‖≤R→‖S‖≤R →
      |opTest l T-opTest l S|≤L*‖T-S‖ := by
  let f := (readLinear (I:=I) (J:=J)).toContinuousLinearMap
  have hsm : ContDiff ℝ 1 (opTest (I:=I) (J:=J) l) := (test_smooth l).comp f.contDiff
  obtain ⟨L,hL⟩ := hsm.contDiffOn.exists_lipschitzOnWith (by decide) (convex_closedBall (0 : EuclideanSpace ℝ I→L[ℝ]EuclideanSpace ℝ J) R) (isCompact_closedBall _ _)
  refine ⟨L,L.coe_nonneg,fun T S hT hS=>?_⟩
  simpa only [Real.dist_eq,dist_eq_norm] using hL.dist_le_mul T (by simpa using hT : T∈Metric.closedBall 0 R) S (by simpa using hS : S∈Metric.closedBall 0 R)

end MultiplicativeConvolutions.EuclideanRankTest
