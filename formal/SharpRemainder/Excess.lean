import SharpRemainder.Evolution

/-! Exponential excess in the logarithmic increment. -/

noncomputable section
namespace SharpRemainder.Law.State

variable (x : State)

theorem lam_unit : x.lam*(1+x.b*x.u) = 1 := by
  have h : x.lam + x.b = 1 := by unfold lam; ring
  linarith [congrArg (fun z : ℝ => x.b*z) x.lam_mul]

theorem w_split : x.w = x.lam*(gen x.u x.ζ x.xs - 1 - x.b*x.u) := by
  unfold w
  linarith [x.lam_unit]

theorem w_lower : x.e + x.f ≤ x.lam*x.w := by
  have hl := gen_lower x.hz x.atoms x.u_pos.le
  change 1+x.b*x.u+x.e*x.u^2+x.f*x.u^3 ≤ _ at hl
  have hp := x.lam_pos
  have hn := x.f_nn
  have hu : 1 ≤ x.u := by
    unfold u
    rw [le_div_iff₀ hp]
    unfold lam
    linarith [x.b_nn]
  have he : x.lam^2 * (x.e*x.u^2 + x.f*x.u^3) = x.e+x.f*x.u := by
    calc
      _ = (x.lam*x.u)^2 * (x.e+x.f*x.u) := by ring
      _ = _ := by rw [lam_mul]; ring
  rw [w_split]
  linarith [mul_le_mul_of_nonneg_left hl (sq_nonneg x.lam),
    mul_le_mul_of_nonneg_left hu hn]

theorem w_nonneg : 0 ≤ x.w := by
  have hp : 0 ≤ x.lam*x.w := by linarith [x.e_nn,x.f_nn,x.w_lower]
  exact nonneg_of_mul_nonneg_right hp x.lam_pos

theorem w_upper : x.w-x.e ≤ 2*x.b*x.w := by
  by_cases hb : 1 ≤ 2*x.b
  · linarith [x.e_nn,mul_le_mul_of_nonneg_right hb x.w_nonneg]
  have hp : x.b < x.lam := by unfold lam; linarith
  have hu : x.b*x.u < 1 := by
    rw [← x.lam_mul]
    exact mul_lt_mul_of_pos_right hp x.u_pos
  have hg := gen_upper x.hz x.atoms x.u_pos.le hu
  change (1-x.b*x.u)*(gen x.u x.ζ x.xs-1-x.b*x.u) ≤ x.e*x.u^2 at hg
  have ht := mul_le_mul_of_nonneg_left hg (sq_nonneg x.lam)
  rw [show x.lam^2 * (x.e*x.u^2) = x.e by
    calc
      _ = x.e*(x.lam*x.u)^2 := by ring
      _ = _ := by rw [lam_mul]; ring] at ht
  have hc : x.lam*(1-x.b*x.u) = 1-2*x.b := by
    have hv : x.lam + x.b = 1 := by unfold lam; ring
    linarith [x.lam_unit]
  rw [show x.lam^2*((1-x.b*x.u)*(gen x.u x.ζ x.xs-1-x.b*x.u)) =
      (1-2*x.b)*x.w by rw [← hc,w_split]; ring] at ht
  linarith

end SharpRemainder.Law.State
