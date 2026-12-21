import CutOverlaps.SpreadShifts
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! The ordinary Euclidean chart has the expected
dimension dependence, including dimension zero. -/

noncomputable section
open Finset
open scoped Classical
namespace CutOverlaps.Dictionary.Dyadic

variable (K : Type*) [Fintype K]

def euclidean : Chart (EuclideanSpace ℝ K) K where
  atCoord := fun i x => x i
  C := Real.sqrt (Fintype.card K)
  nn := Real.sqrt_nonneg _
  diameter := by
    intro x y r hr near
    rw [EuclideanSpace.dist_eq]
    have h : ∑ i, dist (x i) (y i)^2 ≤ ∑ _ : K, r^2 := by
      refine sum_le_sum fun i _ => pow_le_pow_left₀ dist_nonneg ?_ _
      rw [Real.dist_eq]
      exact near i
    refine (Real.sqrt_le_sqrt h).trans_eq ?_
    rw [sum_const,card_univ,nsmul_eq_mul,Real.sqrt_mul (by positivity),Real.sqrt_sq hr]

def ball : Set (EuclideanSpace ℝ K) := Metric.closedBall 0 1

theorem height (p : Law (EuclideanSpace ℝ K)) (h : ℤ) :
    (euclidean K).ordinary p h ≤
      (Fintype.card (K → Fin 3):ℝ)*Real.sqrt (Fintype.card K) :=
  (euclidean K).ordinary_bound p h

theorem entropy (p : Law (EuclideanSpace ℝ K)) (T : Finset ℤ) :
    ∑ h ∈ T, (euclidean K).ordinary p h ≤
      2*((Fintype.card (K → Fin 3):ℝ)*Real.sqrt (Fintype.card K))*p.information :=
  (euclidean K).ordinary_budget p T

end CutOverlaps.Dictionary.Dyadic
