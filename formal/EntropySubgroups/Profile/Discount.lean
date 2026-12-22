import EntropySubgroups.Profile.Binary

/-!
# The scale of the strict inequality

The first factor is the smaller of the two unnormalised Gaussian
weights after setting the larger one equal to one. The last factor
accounts for the distance to a subgroup entropy.
-/

noncomputable section
open Real
namespace EntropySubgroups.Profile

def discount (c C u v R : ℝ) :=
  c * exp (-(2*|u-v|)) * exp (-C*(exp R)^2)

variable {c C u v R : ℝ}

theorem discount_pos (hc : 0 < c) : 0 < discount c C u v R := by
  unfold discount
  positivity

theorem discount_le (hc : 0 < c) (hc' : c ≤ 1/32) (hC : 0 < C) :
    discount c C u v R ≤ exp (-(2*|u-v|))/32 := by
  have he : exp (-C*(exp R)^2) ≤ 1 :=
    exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _))
  unfold discount
  refine (mul_le_of_le_one_right (by positivity) he).trans ?_
  linarith only [mul_le_mul_of_nonneg_right hc' (exp_pos (-(2*|u-v|))).le]

theorem discount_max (hc : 0 < c) (hc' : c ≤ 1/32) (hC : 0 < C) :
    max u v + discount c C u v R ≤ bench u v := by
  have h := discount_le (u := u) (v := v) (R := R) hc hc' hC
  linarith only [h, max_gap u v, exp_pos (-(2*|u-v|))]

theorem discount_comm (c C u v R : ℝ) :
    discount c C u v R = discount c C v u R := by
  rw [discount, discount, abs_sub_comm u v]

theorem bench_comm (u v : ℝ) : bench u v = bench v u := by
  rw [bench, bench, add_comm]

theorem discount_shift (c C u v R d : ℝ) :
    discount c C (d+u) (d+v) R = discount c C u v R := by
  rw [discount, discount, add_sub_add_left_eq_sub]

theorem bench_shift (u v d : ℝ) :
    bench (d+u) (d+v) = d + bench u v := by
  unfold bench
  rw [mul_add, mul_add, exp_add, exp_add, ← mul_add,
    log_mul (exp_pos _).ne' (by positivity), log_exp]
  ring

end EntropySubgroups.Profile
