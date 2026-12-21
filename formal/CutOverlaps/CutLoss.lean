import CutOverlaps.CutSummands

/-! Deduce the full Euclidean independent-sum input
from the scalar threshold bound alone. -/

noncomputable section
open scoped Classical
namespace CutOverlaps.Dictionary.Narrow

variable {K : Type*} [Fintype K] {c : ℝ}

def uniform (K : Type*) [Fintype K] (c : ℝ) :=
  ∀ (m : ℕ) (p : Fin m → Law (EuclideanSpace ℝ K)), Scalar (copies p) c

def loss (nn : 0 ≤ c) (scalar : uniform K c) :
    Dyadic.Loss (Dyadic.euclidean K).three (Dyadic.ball K) where
  C m := 1 + 48*c*(m:ℝ)*Fintype.card K + 3*(m:ℝ)*Fintype.card K
  pos m := (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))
  independent := by
    intro m _ p valid
    refine (adding p nn (scalar m p) valid).trans (add_le_add le_rfl ?_)
    let A := 48*c*(m:ℝ)*Fintype.card K
    let B := 3*(m:ℝ)*Fintype.card K
    have posA : 0 ≤ A := by unfold A; positivity
    have posB : 0 ≤ B := by unfold B; positivity
    have pos := correlations_nonnegative p
    change A*_ + B ≤ (1+A+B)*(1+collisions (Dyadic.euclidean K).ordinary p)
    linarith only [pos,posA,mul_nonneg posB pos]

end CutOverlaps.Dictionary.Narrow
