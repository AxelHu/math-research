import CutOverlaps.GrowthDivision

/-! An elementary disk-to-point estimate for polynomials.
Each division loses the same factor regardless of the degree.
Keeping this factor exponential in the degree will suffice. -/

noncomputable section
open Polynomial Set Metric
namespace CutOverlaps.Growth

variable {P : ℂ[X]} {c z : ℂ} {M R K : ℝ}

theorem divide_bound (pos : 0 < R) (small : ∀ x ∈ ball c R, ‖P.eval x‖ ≤ M) :
    ∀ x ∈ ball c R, ‖(divide P c).eval x‖ ≤ 2*M/R := by
  have diff : DifferentiableOn ℂ (fun x => P.eval x) (ball c R) :=
    fun x _ => (P.hasDerivAt x).differentiableAt.differentiableWithinAt
  intro x hx
  rw [divide_value]
  refine Complex.norm_dslope_le_div_of_mapsTo_ball diff ?_ hx
  intro y hy
  apply mem_closedBall.mpr
  rw [dist_eq_norm,two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (small y hy) (small c (mem_ball_self pos)))

theorem polynomial (n : ℕ) (degree_le : P.natDegree ≤ n)
    (pos : 0 < R) (small : ∀ x ∈ ball c R, ‖P.eval x‖ ≤ M)
    (cost : 1+2*dist z c/R ≤ K) : ‖P.eval z‖ ≤ K^n*M := by
  have high : 1 ≤ K := (le_add_of_nonneg_right
    (div_nonneg (mul_nonneg (by norm_num) dist_nonneg) pos.le)).trans cost
  have pk := zero_lt_one.trans_le high
  induction n generalizing P M with
  | zero =>
    have eq : P = C (P.coeff 0) := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero degree_le)
    have low := small c (mem_ball_self pos)
    rw [pow_zero,one_mul,eq,eval_C]
    rw [eq,eval_C] at low
    exact low
  | succ n ih =>
    have step : (divide P c).natDegree ≤ n := by rw [degree]; omega
    have prev := ih step (divide_bound pos small)
    have near := small c (mem_ball_self pos)
    have nn := (norm_nonneg _).trans near
    have diff : ‖P.eval z - P.eval c‖ ≤ dist z c * (K^n*(2*M/R)) := by
      rw [←divide_mul,norm_mul,←dist_eq_norm]
      exact mul_le_mul_of_nonneg_left prev dist_nonneg
    have one := le_mul_of_one_le_left nn (one_le_pow₀ (n := n) high)
    refine (norm_le_norm_sub_add _ _).trans ((add_le_add diff (near.trans one)).trans ?_)
    calc
      _ = (1+2*dist z c/R)*(K^n*M) := by ring
      _ ≤ K*(K^n*M) := mul_le_mul_of_nonneg_right cost (by positivity)
      _ = K^(n+1)*M := by ring

end CutOverlaps.Growth
