import ConditionalPowers.OriginalReturnTopology

/-! Elementary operator estimates for closed subgroups of the isometries.
The linear approximation of the nth power has an error at most
(n ‖g - 1‖)^2. No logarithm of a matrix or Lie theory is used. -/

noncomputable section
open Set Topology
namespace ConditionalPowers.OriginalRotationTopology

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {K : Subgroup (Rot V)}

def matrix (x : K) : Op V := op x.val
def step (x : K) : Op V := matrix x - matrix (1 : K)

theorem matrix_mul (x y : K) : matrix (x*y) = (matrix x).comp (matrix y) := rfl

theorem step_cont : Continuous (step (K := K)) :=
  (induced.continuous.fst.comp continuous_subtype_val).sub continuous_const

theorem step_injective : Function.Injective (step (K := K)) := by
  intro x y h
  have e : matrix x = matrix y := sub_left_inj.mp h
  exact Subtype.ext (LinearIsometryEquiv.ext fun z => congrArg (fun f : Op V => f z) e)

@[simp] theorem step_one : step (1 : K) = 0 := sub_self _

theorem step_ne_zero {x : K} (h : x ≠ 1) : step x ≠ 0 := by
  intro he
  exact h (step_injective (he.trans step_one.symm))

theorem left_bound (x y z : K) :
    ‖step (x*y) - step (x*z)‖ ≤ ‖step y - step z‖ := by
  simp only [step,sub_sub_sub_cancel_right,matrix_mul,←ContinuousLinearMap.comp_sub]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (op_bound x.val))

theorem left_invariant (x y z : K) :
    ‖step (x*y) - step (x*z)‖ = ‖step y - step z‖ := by
  apply le_antisymm (left_bound x y z)
  simpa using left_bound x⁻¹ (x*y) (x*z)

theorem step_add (x y : K) :
    step (x*y) = step x + (matrix x).comp (step y) := by
  unfold step
  rw [matrix_mul,ContinuousLinearMap.comp_sub,←matrix_mul,←matrix_mul,mul_one]
  abel

theorem step_pow_bound (x : K) (n : ℕ) : ‖step (x^n)‖ ≤ n * ‖step x‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,step_add,Nat.cast_succ,add_mul,one_mul]
    refine (norm_add_le _ _).trans (add_le_add ih ?_)
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (op_bound _))

theorem step_second (x y : K) :
    step (x*y) = step x + step y + (step x).comp (step y) := by
  rw [step_add]
  have h : (step x).comp (step y) = (matrix x).comp (step y) - step y := by
    unfold step
    rw [ContinuousLinearMap.sub_comp]
    rfl
  rw [h]
  abel

theorem step_pow_error (x : K) (n : ℕ) :
    ‖step (x^n) - (n : ℝ) • step x‖ ≤ (n * ‖step x‖)^2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,step_second,Nat.cast_succ,add_smul,one_smul,
      show step (x^n) + step x + (step (x^n)).comp (step x) -
        ((n : ℝ) • step x + step x) =
        (step (x^n) - (n : ℝ) • step x) + (step (x^n)).comp (step x) by abel]
    refine (norm_add_le _ _).trans ((add_le_add ih
      ((ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right (step_pow_bound x n) (norm_nonneg _)))).trans ?_)
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sq_nonneg ‖step x‖)]

end ConditionalPowers.OriginalRotationTopology
