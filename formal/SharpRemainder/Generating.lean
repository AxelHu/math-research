import SharpRemainder.Missing

/-! Lower and upper estimates for the generating function at a nonnegative
argument. They are uniform in the list length. -/

noncomputable section
namespace SharpRemainder.Law

variable {a ζ u : ℝ} {xs : List ℝ}

theorem exp_three (hz : 0 ≤ ζ) : 1 + ζ + ζ^2/2 + ζ^3/6 ≤ Real.exp ζ := by
  have h := Real.sum_le_exp_of_nonneg hz 4
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

theorem gen_lower (hz : 0 ≤ ζ) (h : bound a xs) (hu : 0 ≤ u) :
    1 + total ζ xs*u + pair ζ xs*u^2 + triple ζ xs*u^3 ≤ gen u ζ xs := by
  induction xs with
  | nil =>
    rw [gen, total, pair, triple]
    linarith [exp_three (mul_nonneg hz hu)]
  | cons x xs ih =>
    have hh := h.head.1
    rw [gen, total, pair, triple]
    linarith [mul_le_mul_of_nonneg_left (ih h.tail) (show 0 ≤ 1+x*u by positivity),
      mul_nonneg (triple_nn hz h.tail) (show 0 ≤ x*u^4 by positivity)]

theorem gen_linear (hz : 0 ≤ ζ) (h : bound a xs) (hu : 0 ≤ u) :
    1 + total ζ xs*u ≤ gen u ζ xs := by
  linarith [gen_lower hz h hu, mul_nonneg (pair_nn hz h) (sq_nonneg u),
    mul_nonneg (triple_nn hz h) (pow_nonneg hu 3)]

theorem gen_ge_one (hz : 0 ≤ ζ) (h : bound a xs) (hu : 0 ≤ u) :
    1 ≤ gen u ζ xs := by
  linarith [gen_linear hz h hu, mul_nonneg (total_nn hz h) hu]

theorem gen_scaled (hz : 0 ≤ ζ) (h : bound a xs) (hu : 0 ≤ u) :
    gen u ζ xs - 1 - total ζ xs*u ≤ 2*pair ζ xs*u^2*gen u ζ xs := by
  induction xs with
  | nil =>
    rw [gen,total,pair]
    have he : (1-ζ*u)*Real.exp (ζ*u) ≤ 1 := by
      have ht := Real.add_one_le_exp (-(ζ*u))
      rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos _)] at ht
      linarith
    linarith [mul_le_mul_of_nonneg_left he (show 0 ≤ 1+ζ*u by positivity)]
  | cons x xs ih =>
    have hx := h.head.1
    have hf : 0 ≤ 1+x*u := by positivity
    have hb := total_nn hz h.tail
    have hp : 0 ≤ x*total ζ xs*u^2 := by positivity
    have hh : 1 ≤ 2*((1+x*u)*gen u ζ xs) :=
      by linarith [gen_ge_one hz h hu, show gen u ζ (x::xs) = (1+x*u)*gen u ζ xs by rfl]
    rw [gen,total,pair]
    linarith [mul_le_mul_of_nonneg_left (ih h.tail) hf, mul_le_mul_of_nonneg_left hh hp]

theorem gen_exp (h : bound a xs) (hu : 0 ≤ u) :
    gen u ζ xs ≤ Real.exp (total ζ xs*u) := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih =>
    rw [gen, total, add_mul (total ζ xs) x u, Real.exp_add, mul_comm (1+x*u)]
    exact mul_le_mul (ih h.tail) (by linarith [Real.add_one_le_exp (x*u)])
      (by have := h.head.1; positivity) (Real.exp_pos _).le

end SharpRemainder.Law
