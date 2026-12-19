import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

noncomputable section

namespace SharpChain

/-- A comparison principle for the quadratic bound on the number of edges.
All counts are allowed to be real here. -/
theorem quad_step {n m E X : ℝ} (hn : 1 ≤ n) (hm : 0 ≤ m) (hX : 0 ≤ X)
    (hE : E * (E - m) ≤ m * n * (n - 1))
    (hf : 0 ≤ X * (m + (n - 1) * X) - m * n) :
    E ≤ m + (n - 1) * X := by
  have ha := mul_nonneg (sub_nonneg.mpr hn) hX
  have hb := mul_nonneg (sub_nonneg.mpr hn) hf
  by_contra! h
  have he : 0 < E + (n - 1) * X := by linarith
  linarith only [hE, hb, mul_pos he (sub_pos.mpr h)]

/-- The first estimate on the missing proportion is independent of rounding. -/
theorem edge_basic {n m E : ℝ} (hn : 2 ≤ n) (hm : n ≤ m)
    (hE : E * (E - m) ≤ m * n * (n - 1)) :
    3 * (n - 1) * (m - 1) ≤ 4 * (n * m - E) := by
  have hf : 0 ≤ (m + 3) / 4 * (m + (n - 1) * ((m + 3) / 4)) - m * n := by
    have ht : 0 ≤ (n + 3) * (m + n) + 6 - 10 * n := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hm) (show 0 ≤ n + 3 by linarith),
        sq_nonneg (n - 1)]
    linarith only [mul_nonneg (sub_nonneg.mpr hm) ht,
      mul_nonneg (show 0 ≤ n - 1 by linarith) (sq_nonneg (n - 3))]
  have he := quad_step (by linarith : 1 ≤ n) (by linarith : 0 ≤ m)
    (by linarith : 0 ≤ (m + 3) / 4) hE hf
  linarith only [he]

/-- Scaled residual for the improved estimate, affine in the smaller part. -/
def residual (n m : ℝ) : ℝ :=
  (7 * m + 121) * (64 * m + (n - 1) * (7 * m + 121)) - 4096 * m * n

theorem residual_le_sixteen {m : ℝ} (h : 2 ≤ m) (k : m ≤ 16) :
    0 ≤ residual m m := by
  have hx : 0 ≤ (49 * m - 435) * (16 - m) + 5773 := by
    linarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr k), h]
  unfold residual
  linarith only [mul_nonneg hx (sub_nonneg.mpr k)]

theorem residual_ge_twentyFour {m : ℝ} (h : 24 ≤ m) :
    0 ≤ residual m m := by
  unfold residual
  linarith only [sub_nonneg.mpr h, sq_nonneg (m - 24),
    mul_nonneg (sub_nonneg.mpr h) (sq_nonneg (m - 24))]

theorem residual_unbalanced {n m : ℝ} (hn : 2 ≤ n) (hm : n + 1 ≤ m) :
    0 ≤ residual n m := by
  have h : 2 ≤ m := by linarith
  have h1 : 0 ≤ residual 1 m := by
    unfold residual
    linarith only [sq_nonneg m, h]
  have h2 : 0 ≤ residual (m - 1) m := by
    unfold residual
    linarith only [mul_nonneg (sub_nonneg.mpr h) (sq_nonneg (m - 20)),
      sq_nonneg (12 * (m - 20) - 187)]
  have hr : 0 ≤ (m - 2) * residual n m := by
    rw [show (m - 2) * residual n m =
        (m - 1 - n) * residual 1 m + (n - 1) * residual (m - 1) m from by
      unfold residual
      ring]
    exact add_nonneg (mul_nonneg (by linarith) h1) (mul_nonneg (by linarith) h2)
  exact nonneg_of_mul_nonneg_right hr (by linarith : 0 < m - 2)

theorem edge_from_residual {n m E : ℝ} (hn : 2 ≤ n) (hm : n ≤ m)
    (hE : E * (E - m) ≤ m * n * (n - 1)) (hf : 0 ≤ residual n m) :
    57 * (n - 1) * (m - 1) - 64 * (n - 1) ≤ 64 * (n * m - E) := by
  let X := (7 * m + 121) / 64
  have hs : 0 ≤ X * (m + (n - 1) * X) - m * n := by
    unfold X
    unfold residual at hf
    linarith only [hf]
  have he := quad_step (by linarith : 1 ≤ n) (by linarith : 0 ≤ m)
    (by unfold X; linarith : 0 ≤ X) hE hs
  unfold X at he
  linarith only [he]

end SharpChain
