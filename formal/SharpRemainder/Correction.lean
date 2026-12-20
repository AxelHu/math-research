import SharpRemainder.Excess

/-! The first correction is nonincreasing on the actual orbit. -/

noncomputable section
namespace SharpRemainder.Law

theorem gen_neg_one {a ζ u : ℝ} {xs : List ℝ} (hz : 0 ≤ ζ)
    (h : bound a xs) (hu : u ≤ 0) (hv : -1 ≤ a*u) :
    gen u ζ xs ≤ 1 := by
  induction xs with
  | nil =>
    rw [gen, Real.exp_le_one_iff]
    exact mul_nonpos_of_nonneg_of_nonpos hz hu
  | cons x xs ih =>
    have hf : 0 ≤ 1+x*u := by linarith [mul_le_mul_of_nonpos_right h.head.2 hu]
    rw [gen]
    linarith [mul_le_mul_of_nonneg_left (ih h.tail) hf,
      mul_nonpos_of_nonneg_of_nonpos h.head.1 hu]

namespace State

variable (x : State)

theorem H_nonneg : 0 ≤ x.H := x.data.hH

theorem H_le : x.H ≤ 1 :=
  gen_neg_one x.hz x.atoms (div_nonpos_of_nonpos_of_nonneg (by norm_num) x.ha.le)
    (by field_simp [x.ha.ne']; linarith)

theorem scaled_w : x.lam*x.w ≤ 2*x.e*gen x.u x.ζ x.xs := by
  have h := gen_scaled x.hz x.atoms x.u_pos.le
  change gen x.u x.ζ x.xs - 1 - x.b*x.u ≤ 2*x.e*x.u^2*gen x.u x.ζ x.xs at h
  rw [w_split, ← mul_assoc]
  apply (mul_le_mul_of_nonneg_left h (mul_nonneg x.lam_pos.le x.lam_pos.le)).trans_eq
  calc
    _ = 2*x.e*(x.lam*x.u)^2*gen x.u x.ζ x.xs := by ring
    _ = _ := by rw [lam_mul]; ring

theorem retained_w : x.data.P*x.w ≤ 2*x.e := by
  calc
    _ = x.H*(x.a*x.w) := by rw [Data.P, data_H, data_a]; ring
    _ ≤ x.H*(x.lam*x.w) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right x.a_lam x.w_nonneg) x.H_nonneg
    _ ≤ x.H*(2*x.e*gen x.u x.ζ x.xs) :=
      mul_le_mul_of_nonneg_left x.scaled_w x.H_nonneg
    _ = (2*x.e)*x.evolve.H := by rw [next_H]; ring
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left x.evolve.H_le x.e_nn]

theorem correction_drop : x.data.A - x.evolve.data.A = x.e - x.data.P*x.w/2 := by
  have hx := Step.first_id x.data
  have hy := Step.first_id x.evolve.data
  rw [data_a, data_b] at hx hy
  rw [next_a, next_b, next_P] at hy
  unfold lam at hy
  linarith

theorem decrease : x.evolve.data.A ≤ x.data.A := by
  linarith [x.correction_drop, x.retained_w]

end State
end SharpRemainder.Law
