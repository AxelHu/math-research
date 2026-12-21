import EntropyIncrements.IntervalCost

/-!
# The tangent bound for the shifted power after taking logarithms
-/

open Finset Filter Real
open scoped Topology
noncomputable section

namespace EntropyIncrements

namespace IntervalCost

theorem exp_scale {k : ℝ} (hk : 1 ≤ k) (x : ℝ) :
    1 + k * (exp x-1) ≤ exp (k*x) := by
  have h₁ := mul_le_mul_of_nonneg_right
    (Real.add_one_le_exp (k*x-x)) (Real.exp_pos x).le
  have h₂ := mul_le_mul_of_nonneg_right
    (Real.add_one_le_exp (-x)) (Real.exp_pos x).le
  rw [← Real.exp_add,sub_add_cancel] at h₁
  rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at h₂
  linarith only [h₁,mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hk)]

namespace Parameters

variable {h b : ℝ} (P : Parameters h b)

theorem tangent {m : ℝ} (hm : 0 ≤ m) :
    log (1+exp h*(exp m-1)) ≤ P.k*m + 2*cost h P.k P.D := by
  have hp : 0 < 1+exp h*(exp m-1) :=
    add_pos_of_pos_of_nonneg zero_lt_one
      (mul_nonneg (exp_pos _).le (sub_nonneg.mpr (Real.one_le_exp_iff.mpr hm)))
  have hc := sub_pos.mpr P.kb
  have hb := sub_pos.mpr P.bl
  rw [P.cost_end,show P.k*m+(P.k*log (1-b)-log (1-P.k*b)) =
    P.k*(m+log (1-b)) - log (1-P.k*b) by ring]
  apply (Real.log_le_iff_le_exp hp).mpr
  rw [exp_sub,exp_log hc]
  apply (le_div_iff₀ hc).mpr
  apply le_trans _ (exp_scale P.kg.le (m+log (1-b)))
  rw [exp_add,exp_log hb]
  have he : exp h*(1-P.k*b) = P.k*(1-b) := P.right.symm
  have hi : (1-exp h)*(1-P.k*b) = 1-P.k := by linarith only [he]
  linarith only [hi,congrArg (fun y => exp m*y) he]

end Parameters
end IntervalCost
end EntropyIncrements
