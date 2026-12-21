import CutOverlaps.WordRatios

/-! The four quantitative conclusions used in product estimates:
a two-sided comparison of derivatives, a two-sided comparison
of secants to the derivative, and the corresponding remainders. -/

noncomputable section
open Set MobiusOverlaps.Cuts
namespace CutOverlaps.Distortion
open Components

variable {A 𝕜 : Type*} [RCLike 𝕜] {g : A → 𝕜 → 𝕜} {Z : Set 𝕜}
    {x y : 𝕜} {D : ℝ}

structure Estimate (a b : 𝕜) (M R d : ℝ) : Prop where
  upper : ‖a‖ ≤ M * ‖b‖
  lower : ‖b‖ ≤ M * ‖a‖
  error : ‖a-b‖ ≤ R*d*‖b‖

namespace Data

variable (s : Data g Z)

def maximum := Real.exp (s.rate * Metric.diam Z)

def loss := s.maximum * s.rate

theorem large : 1 ≤ s.maximum :=
  Real.one_le_exp_iff.mpr (mul_nonneg s.rate_nonneg Metric.diam_nonneg)

theorem loss_nn : 0 ≤ s.loss := mul_nonneg (zero_le_one.trans s.large) s.rate_nonneg

theorem estimate {a b : 𝕜} (hx : x ∈ Z) (hy : y ∈ Z)
    (h : Pair a b (s.rate*dist y x)) : Estimate a b s.maximum s.loss (dist y x) := by
  have le := mul_le_mul_of_nonneg_left
    (Metric.dist_le_diam_of_mem s.compact.isBounded hy hx) s.rate_nonneg
  have pair := h.mono le
  refine ⟨pair.forward.growth,pair.reverse.growth,?_⟩
  rw [loss,mul_assoc s.maximum]
  exact h.forward.linear (mul_nonneg s.rate_nonneg dist_nonneg) le

theorem secants (n : ℕ) (w : Path A) (hx : x ∈ Z) (hy : y ∈ Z) :
    Estimate (dslope (composeMaps g n w) x y) (deriv (composeMaps g n w) x)
      s.maximum s.loss (dist y x) :=
  s.estimate hx hy (s.all_words n w hx hy).1

theorem derivatives (n : ℕ) (w : Path A) (hx : x ∈ Z) (hy : y ∈ Z) :
    Estimate (deriv (composeMaps g n w) y) (deriv (composeMaps g n w) x)
      s.maximum s.loss (dist y x) :=
  s.estimate hx hy (s.all_words n w hx hy).2

theorem quadratic (n : ℕ) (w : Path A) (hx : x ∈ Z) (hy : y ∈ Z) :
    ‖composeMaps g n w y - composeMaps g n w x - (y-x)*deriv (composeMaps g n w) x‖ ≤
      s.loss * dist y x ^ 2 * ‖deriv (composeMaps g n w) x‖ := by
  rw [←secant_mul,←mul_sub,norm_mul,←dist_eq_norm y x]
  exact (mul_le_mul_of_nonneg_left (s.secants n w hx hy).error dist_nonneg).trans_eq (by ring)

theorem bilipschitz (n : ℕ) (w : Path A) (hx : x ∈ Z) (hy : y ∈ Z) :
    dist (composeMaps g n w y) (composeMaps g n w x) ≤
        s.maximum * ‖deriv (composeMaps g n w) x‖ * dist y x ∧
      ‖deriv (composeMaps g n w) x‖ * dist y x ≤
        s.maximum * dist (composeMaps g n w y) (composeMaps g n w x) := by
  have d := s.secants n w hx hy
  rw [←distance]
  constructor
  · exact (mul_le_mul_of_nonneg_left d.upper dist_nonneg).trans_eq (mul_comm _ _)
  exact (mul_le_mul_of_nonneg_right d.lower dist_nonneg).trans_eq (by ring)

end Data
end CutOverlaps.Distortion
