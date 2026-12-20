import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The entropy of a split is controlled by the information of one binary test.
The weights can be unnormalized, and zero output masses are allowed.
All logarithms here are natural, so no change-of-base factor is needed. -/

noncomputable section
namespace AnalyticOverlaps.Test
open Real

def L (x : ℝ) := x * log x

def h (a b : ℝ) := L (a+b) - L a - L b

/-- Tangent inequality for the exponential, in a form which does not
divide by an output mass when that mass vanishes. -/
lemma tangent {x y t : ℝ} (hx : 0 ≤ x) (hy : 0 < y) (ht : 0 < t) :
    x * log t - y * t + x ≤ L x - x * log y := by
  rcases hx.eq_or_lt with rfl | hx
  · simp only [L, zero_mul]
    linarith [mul_pos hy ht]
  have hlog := log_le_sub_one_of_pos (show 0 < y*t/x by positivity)
  rw [log_div (by positivity) hx.ne', log_mul hy.ne' ht.ne'] at hlog
  have hm := mul_le_mul_of_nonneg_left hlog hx.le
  rw [mul_sub, mul_sub, mul_div_cancel₀ _ hx.ne'] at hm
  unfold L
  linarith

/-- Each output atom separately gives this lower bound for the
contribution of the test to the relative entropy. -/
lemma atom {x y p q t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hp : 0 < p) (hq : 0 < q) (hs : p+q = 1) (ht : 0 < t) :
    x * log t - (t-1)*p*(x+y) ≤
      L x + L y - L (x+y) - x * log p - y * log q := by
  rcases (add_nonneg hx hy).eq_or_lt with he | hxy
  · have hx0 : x = 0 := by linarith
    have hy0 : y = 0 := by linarith
    simp [hx0, hy0, L]
  have hu := tangent hx (mul_pos hp hxy) ht
  have hv := tangent hy (mul_pos hq hxy) zero_lt_one
  rw [log_mul hp.ne' hxy.ne'] at hu
  rw [log_mul hq.ne' hxy.ne', log_one] at hv
  rw [show L (x+y) = (x+y) * log (x+y) from rfl]
  linarith [congrArg (fun z : ℝ => z * (x+y)) hs]

lemma tilt_lower {t : ℝ} (ht : 0 ≤ t) :
    t - t^2 ≤ log (1+t) := by
  have hu : 0 < 1+t := by linarith
  have hl := log_le_sub_one_of_pos (inv_pos.mpr hu)
  rw [log_inv] at hl
  suffices hs : (1+t)⁻¹ ≤ 1-t+t^2 by linarith
  rw [inv_le_iff_one_le_mul₀ hu]
  nlinarith [show 0 ≤ t^3 by positivity]

lemma split_upper {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    h a b ≤ a * log ((a+b)/a) + a := by
  have hc := add_pos ha hb
  have hx := log_le_sub_one_of_pos (div_pos hc hb)
  rw [log_div hc.ne' hb.ne'] at hx
  have hm := mul_le_mul_of_nonneg_left hx hb.le
  rw [mul_sub, mul_sub, mul_div_cancel₀ _ hb.ne'] at hm
  rw [log_div hc.ne' ha.ne']
  unfold h L
  linarith

/-- One test with true mass u and false mass v. The lower bound on
the child weight relative to the false positive rate is used only
for the large tilt. -/
theorem split {a b u v β J : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hβ : 0 < β) (hβ1 : β ≤ 1)
    (hu : β*a ≤ u) (hu1 : u ≤ a)
    (hv : v ≤ β*b/2) (hv1 : v ≤ a)
    (info : ∀ t : ℝ, 0 < t →
       u * log t - (t-1)*(a/(a+b))*(u+v) ≤ J) :
    β^3 * h a b ≤ 193 * J := by
  have hb := ha.trans_le hab
  have hc := add_pos ha hb
  have hu0 := (mul_pos hβ ha).le.trans hu
  have sep : β*a/4 ≤ u - a/(a+b)*(u+v) := by
    rw [le_sub_comm, div_mul_eq_mul_div, div_le_iff₀ hc]
    nlinarith [mul_le_mul_of_nonneg_right hu hb.le,
      mul_le_mul_of_nonneg_left hv ha.le,
      mul_le_mul_of_nonneg_left hab (mul_pos hβ ha).le]
  have small := info (1+β/8) (by positivity)
  have low := mul_le_mul_of_nonneg_left (tilt_lower (show 0 ≤ β/8 by positivity)) hu0
  have gain : a * β^2 ≤ 64 * J := by
    linarith [mul_le_mul_of_nonneg_left sep hβ.le,
      mul_le_mul_of_nonneg_left hu1 (sq_nonneg β)]
  have hj : 0 ≤ J := by nlinarith [mul_nonneg ha.le (sq_nonneg β)]
  have large := info ((a+b)/a) (div_pos hc ha)
  have ident : ((a+b)/a-1)*(a/(a+b)) = b/(a+b) := by field_simp; ring
  rw [ident] at large
  have hlog := log_nonneg (show 1 ≤ (a+b)/a by
    rw [le_div_iff₀ ha]
    linarith)
  have hmass : b/(a+b)*(u+v) ≤ 2*a := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hc]
    nlinarith [mul_le_mul_of_nonneg_left (show u+v ≤ 2*a by linarith) hb.le]
  have estimate : β*h a b ≤ J + 3*a := by
    linarith [mul_le_mul_of_nonneg_right hu hlog,
      mul_le_mul_of_nonneg_left (split_upper ha hb) hβ.le,
      mul_le_mul_of_nonneg_right hβ1 ha.le]
  have hβ2 : β^2 ≤ 1 := by nlinarith
  linarith [mul_le_mul_of_nonneg_left estimate (sq_nonneg β),
    mul_le_mul_of_nonneg_right hβ2 hj]

end AnalyticOverlaps.Test
