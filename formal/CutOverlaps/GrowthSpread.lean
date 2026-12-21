import CutOverlaps.GrowthCross

/-! Compare the two uniform norms. This bound is insensitive
to cancellation causing the inner norm to be very small. -/

noncomputable section
open Polynomial Set Metric
namespace CutOverlaps.Growth.Fraction

variable {J : Set ℂ} {n k : ℕ} {f h : ℂ → ℂ}
    (P : Fraction J f n) (Q : Fraction J h n)
    {c z : ℂ} {R E : ℝ}

include P Q in
theorem spread (pos : 0 < R) (inside : ball c R ⊆ J) (hz : z ∈ J)
    (cost : 1+2*dist z c/R ≤ (2:ℝ)^k)
    (nn : 0 ≤ E) (small : ∀ x ∈ ball c R, dist (f x) (h x) ≤ E) :
    dist (f z) (h z) ≤ (2:ℝ)^((k+1)*(n+n))*E := by
  have low (x : ℂ) (hx : x ∈ ball c R) :
      ‖(P.cross Q).eval x‖ ≤ E*((2:ℝ)^(n+n)*P.weight Q z) := by
    rw [P.cross_size Q (inside hx)]
    exact mul_le_mul (small x hx) (P.weight_ratio Q (inside hx) hz)
      (P.weight_positive Q (inside hx)).le nn
  apply le_of_mul_le_mul_right _ (P.weight_positive Q hz)
  rw [←P.cross_size Q hz]
  refine (polynomial (n+n) (P.cross_degree Q) pos low cost).trans_eq ?_
  rw [←pow_mul,add_mul,one_mul,pow_add]
  ring

end CutOverlaps.Growth.Fraction
