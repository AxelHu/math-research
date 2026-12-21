import CutOverlaps.DiscLog

/-! A zero-free factor on radius 8r costs at most two binary
units of log modulus per unit of rank on radius 2r. -/

noncomputable section
open Set Metric
namespace CutOverlaps.Zeros

variable {f h : ℂ → ℂ} {c z : ℂ} {r M : ℝ} {n : ℕ}

theorem derivative_bound (pos : 0 < r) (size : 0 < M)
    (diff : DifferentiableOn ℂ h (ball c (8*r)))
    (base : h c = 0) (upper : ∀ z ∈ ball c (8*r), (h z).re ≤ M)
    (near : z ∈ closedBall c (2*r)) :
    ‖h z‖ ≤ 2*M ∧ ‖deriv h z‖ ≤ 4*M/r := by
  have h8 : 2*(4*r) = 8*r := by ring
  have est (w : ℂ) (hw : w ∈ closedBall c (4*r)) : ‖h w‖ ≤ 2*M :=
    centered_bound (by positivity) size (h8.symm ▸ diff) base (h8.symm ▸ upper) hw
  have hz := mem_closedBall.mp near
  have a := est z (mem_closedBall.mpr (by linarith only [pos,hz]))
  have sub : ball z r ⊆ ball c (8*r) := by
    intro w hw
    have low := mem_ball.mp hw
    exact mem_ball.mpr ((dist_triangle _ z _).trans_lt (by linarith only [hz,low,pos]))
  refine ⟨a,Complex.norm_deriv_le_div_of_mapsTo_ball (diff.mono sub) ?_ pos⟩
  intro w hw
  have low := mem_ball.mp hw
  have mid : w ∈ closedBall c (4*r) :=
    mem_closedBall.mpr ((dist_triangle _ z _).trans (by linarith only [hz,low,pos]))
  rw [mem_closedBall,dist_eq_norm]
  exact (norm_sub_le _ _).trans (by linarith only [est w mid,a])

def logBudget (n : ℕ) := (n+1:ℕ) * Real.log 2

theorem budget_exp (n : ℕ) : Real.exp (logBudget n) = (2:ℝ)^(n+1) := by
  rw [logBudget,Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ)<2)]

theorem budget_pos (n : ℕ) : 0 < logBudget n :=
  mul_pos (by positivity) (Real.log_pos (by norm_num))

theorem budget_le (n : ℕ) : logBudget n ≤ ((n+1:ℕ):ℝ) := by
  have e := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  exact mul_le_of_le_one_right (by positivity) (by linarith only [e])

theorem zero_free (pos : 0 < r) (diff : DifferentiableOn ℂ f (ball c (8*r)))
    (live : ∀ z ∈ ball c (8*r), f z ≠ 0)
    (norm : ∀ z ∈ ball c (8*r), ‖f z‖ ≤ (2:ℝ)^n * ‖f c‖)
    (near : z ∈ closedBall c (2*r)) :
    ‖f c‖ ≤ (2:ℝ)^(2*(n+1)) * ‖f z‖ ∧
      ‖deriv f z / f z‖ ≤ 4*((n+1:ℕ):ℝ)/r := by
  obtain ⟨h,hc,eq⟩ := logarithm (by positivity) diff live
  have hd : DifferentiableOn ℂ h (ball c (8*r)) :=
    fun w hw => (eq w hw).1.differentiableAt.differentiableWithinAt
  have upper (w : ℂ) (hw : w ∈ ball c (8*r)) : (h w).re ≤ logBudget n := by
    rw [←Real.exp_le_exp,budget_exp]
    have hpos := norm_pos_iff.mpr (live c (mem_ball_self (by positivity)))
    have a := norm w hw
    rw [(eq w hw).2,norm_mul,Complex.norm_exp] at a
    exact ((mul_le_mul_iff_left₀ hpos).mp a).trans
      (pow_le_pow_right₀ (by norm_num) (Nat.le_succ _))
  obtain ⟨sz,der⟩ := derivative_bound pos (budget_pos n) hd hc upper near
  have hz : z ∈ ball c (8*r) :=
    mem_ball.mpr ((mem_closedBall.mp near).trans_lt (by linarith only [pos]))
  rw [(eq z hz).1.deriv] at der
  refine ⟨?_,der.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (budget_le n) (by norm_num)) pos.le)⟩
  have lower : -(h z).re ≤ 2*logBudget n := by
    exact (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans sz)
  have ex := Real.exp_le_exp.mpr lower
  rw [Real.exp_neg,two_mul,Real.exp_add,budget_exp,inv_le_iff_one_le_mul₀ (Real.exp_pos _)] at ex
  rw [(eq z hz).2,norm_mul,Complex.norm_exp,two_mul,pow_add,←mul_assoc]
  exact le_mul_of_one_le_left (norm_nonneg _) (by linarith only [ex])

end CutOverlaps.Zeros
