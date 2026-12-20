import TangentChains.LiftRows
import Mathlib.Analysis.Convex.Basic

/-! Convex mixing of normalized rows preserves their constraints,
and both the position and defect are affine. -/

noncomputable section
namespace TangentChains.Marked

variable {n : ℕ} {a b : ℝ}

theorem scalar_mix (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a+b = 1) (x y : ℝ) :
    (a*x + b*y)^2 ≤ a*x^2 + b*y^2 := by
  calc
    _ = (a+b) * (a*x^2 + b*y^2) - a*b*(x-y)^2 := by ring
    _ ≤ _ := by
      rw [hs,one_mul]
      exact sub_le_self _ (mul_nonneg (mul_nonneg ha hb) (sq_nonneg _))

theorem sq_mix (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a+b = 1) (x y : Vec n) :
    sq (a • x + b • y) ≤ a * sq x + b * sq y := by
  simp only [sq,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun _ _ => scalar_mix ha hb hs _ _

theorem rows_convex (k : Fin n) : Convex ℝ (rows k) := by
  intro x hx y hy a b ha hb hs
  constructor
  · intro i
    constructor
    · refine (sq_mix ha hb hs (x.1 i) (y.1 i)).trans ?_
      have hu := mul_le_mul_of_nonneg_left (hx.1 i).1 ha
      have hv := mul_le_mul_of_nonneg_left (hy.1 i).1 hb
      linarith only [hu,hv,hs]
    intro j hj
    change a * x.1 i j + b * y.1 i j = 0
    rw [(hx.1 i).2 j hj,(hy.1 i).2 j hj,mul_zero,mul_zero,add_zero]
  refine (add_le_add (sq_mix ha hb hs (x.1 k) (y.1 k))
    (scalar_mix ha hb hs x.2 y.2)).trans ?_
  linarith only [mul_le_mul_of_nonneg_left hx.2 ha,mul_le_mul_of_nonneg_left hy.2 hb,hs]

theorem position_mix (hs : a+b = 1) (x y : Rows n) :
    position (a • x + b • y) = a • position x + b • position y := by
  ext j
  change center j + ∑ i, (a * x.1 i j + b * y.1 i j) =
    a * position x j + b * position y j
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,position,position]
  linarith only [congrArg (fun r => r * center j) hs]

theorem defect_mix (hs : a+b = 1) (x y : Rows n) :
    defect (a • x + b • y) = a * defect x + b * defect y := by
  change (a * x.2 + b * y.2) + ∑ i, (1 - orientation i * (a*x.1 i i + b*y.1 i i)) =
    a * defect x + b * defect y
  have he (i : Fin n) : 1 - orientation i * (a*x.1 i i + b*y.1 i i) =
      a * (1 - orientation i * x.1 i i) + b * (1 - orientation i * y.1 i i) := by
    linarith only [hs]
  simp only [he,Finset.sum_add_distrib,← Finset.mul_sum,defect]
  ring

end TangentChains.Marked
