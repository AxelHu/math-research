module

public import Mathlib.Algebra.Polynomial.Roots

/-!
# Reversing an increment along a line

Write the polynomial in two parameters as P(A,T), where A is the base
point and T the increment. Its two restrictions P(0,T) and P(A,-A)
reverse the roles of the endpoints. Their first surviving coefficients
agree up to the sign of the degree.
-/

@[expose] public section

namespace CommutingLifts.RibbonFiltration
noncomputable section

open Polynomial Finset
open scoped Classical

variable {K : Type*} [Field K]

/-- The polynomial in the increment at a fixed base point. -/
def fiber (p : K[X][X]) (a : K) : K[X] :=
  p.map (evalRingHom a)

theorem fiber_coeff (p : K[X][X]) (a : K) (j : ℕ) :
    (fiber p a).coeff j = (p.coeff j).eval a :=
  coeff_map (evalRingHom a) j

theorem reverse_eval (p : K[X][X]) (a : K) :
    (p.eval (-X)).eval a = (fiber p a).eval (-a) := by
  have e : evalRingHom a (-X) = -a := by rw [map_neg]; exact congrArg Neg.neg eval_X
  rw [← e]
  exact (eval_map_apply (p := p) (evalRingHom a) (-X)).symm

theorem axis_sign {p : K[X][X]} {k : ℕ} (h : X^k ∣ p) :
    (p.eval (-X)).coeff k = (-1 : K)^k * (fiber p 0).coeff k := by
  obtain ⟨q,rfl⟩ := h
  have hc : (-1 : K[X])^k = C ((-1 : K)^k) := by simp
  rw [fiber_coeff,eval_mul,eval_pow,eval_X,neg_pow,hc,mul_assoc,
    coeff_C_mul,coeff_X_pow_mul',coeff_X_pow_mul']
  simp only [le_refl,ite_true,Nat.sub_self,coeff_zero_eq_eval_zero]
  have e : (evalRingHom (0 : K)) (-X) = 0 := by
    rw [map_neg,show (evalRingHom (0 : K)) X = 0 from eval_X,neg_zero]
  have f := eval_map_apply (p := q) (evalRingHom (0 : K)) (-X)
  have g := eval_map_apply (p := q) (evalRingHom (0 : K)) 0
  rw [e] at f
  rw [map_zero] at g
  exact congrArg (((-1 : K)^k) * ·) (f.symm.trans g)

theorem fiber_divisibility [Infinite K] {p : K[X][X]} {k : ℕ}
    (h : ∀ a : K, ∀ j < k, (fiber p a).coeff j = 0) : X^k ∣ p := by
  apply X_pow_dvd_iff.mpr
  intro j hj
  apply Polynomial.funext
  intro a
  rw [eval_zero,← fiber_coeff]
  exact h a j hj

/-- Scalar polynomial of a linear observation on a line. -/
def observe (n : ℕ) (v : ℕ → K) : K[X] :=
  ∑ i ∈ range (n+1), C (v i) * X^i

theorem observe_coeff (n : ℕ) (v : ℕ → K) {i : ℕ} (hi : i ≤ n) :
    (observe n v).coeff i = v i := by
  unfold observe
  rw [finsetSum_coeff,sum_eq_single_of_mem i (mem_range.mpr (Nat.lt_succ_of_le hi))]
  · rw [coeff_C_mul,coeff_X_pow,ite_eq_left rfl,mul_one]
  · intro j _ hj
    rw [coeff_C_mul,coeff_X_pow,ite_eq_right hj.symm,mul_zero]

theorem observe_eval (n : ℕ) (v : ℕ → K) (a : K) :
    (observe n v).eval a = ∑ i ∈ range (n+1), a^i * v i := by
  unfold observe
  rw [eval_finsetSum]
  apply sum_congr rfl
  intro i _
  rw [eval_mul,eval_C,eval_pow,eval_X,mul_comm]

end
end CommutingLifts.RibbonFiltration
