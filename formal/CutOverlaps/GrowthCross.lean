import CutOverlaps.GrowthDisk

/-! Clear both denominators. The relative size of their
product, rather than the absolute size of either one, is what
enters the estimate. -/

noncomputable section
open Polynomial Set
namespace CutOverlaps.Growth.Fraction

variable {J : Set ℂ} {n : ℕ} {f h : ℂ → ℂ}
    (P : Fraction J f n) (Q : Fraction J h n)

def cross := P.top*Q.bottom-Q.top*P.bottom

def weight (z : ℂ) := ‖P.bottom.eval z‖ * ‖Q.bottom.eval z‖

theorem cross_degree : (P.cross Q).natDegree ≤ n+n :=
  (natDegree_sub_le _ _).trans (max_le (natDegree_mul_le_of_le P.numerator Q.denominator)
    (natDegree_mul_le_of_le Q.numerator P.denominator))

theorem weight_positive {z : ℂ} (hz : z ∈ J) : 0 < P.weight Q z :=
  mul_pos (norm_pos_iff.mpr (P.away z hz)) (norm_pos_iff.mpr (Q.away z hz))

theorem weight_ratio {x y : ℂ} (hx : x ∈ J) (hy : y ∈ J) :
    P.weight Q x ≤ (2:ℝ)^(n+n) * P.weight Q y := by
  unfold weight
  refine (mul_le_mul (P.cost x hx y hy) (Q.cost x hx y hy)
    (norm_nonneg _) (by positivity)).trans_eq ?_
  rw [pow_add]
  ring

theorem cross_size {z : ℂ} (hz : z ∈ J) :
    ‖(P.cross Q).eval z‖ = dist (f z) (h z)*P.weight Q z := by
  have eq : (P.cross Q).eval z = (f z-h z)*(P.bottom.eval z*Q.bottom.eval z) := by
    rw [cross,eval_sub,eval_mul,eval_mul,P.value z hz,Q.value z hz]
    ring
  rw [eq,norm_mul,←dist_eq_norm,norm_mul]
  rfl

end CutOverlaps.Growth.Fraction
