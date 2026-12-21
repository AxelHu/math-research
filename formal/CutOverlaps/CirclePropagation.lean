import CutOverlaps.CircleBarrier

/-! Polynomial equations make the sup norm on a disk
control the norm on the doubled disk. The logarithm of
the loss is a polynomial in the degree bound. -/

noncomputable section
open Metric Polynomial Finset
namespace CutOverlaps.Barrier

variable {c y : ℂ} {r M : ℝ} {n : ℕ} {f : ℂ → ℂ} {U : Set ℂ}

def Equation (n : ℕ) (f : ℂ → ℂ) (U : Set ℂ) : Prop :=
  ∃ P : ℕ → ℂ[X], (∀ i ∈ range n, (P i).natDegree ≤ n) ∧
    (∃ i ∈ range n, P i ≠ 0) ∧ ∀ z ∈ U, ∑ i ∈ range n, value P f z i = 0

theorem Equation.grow (eq : Equation n f U) (diff : DifferentiableOn ℂ f U)
    (pos : 0 < r) (inside : ball c (3*r) ⊆ U)
    (positive : 0 < M) (small : ∀ x ∈ ball c r, ‖f x‖ ≤ M)
    (hy : y ∈ ball c (2*r)) : ‖f y‖ ≤ M * 2^loss n := by
  by_cases same : c = y
  · subst y
    exact (small _ (mem_ball_self pos)).trans
      (le_mul_of_one_le_right positive.le (one_le_pow₀ (by norm_num)))
  obtain ⟨P,size,live,relation⟩ := eq
  obtain ⟨a,R,pr,short,hit,sub,⟨x,hx,hc⟩,clear⟩ :=
    contour (roots P n) (count size) pos hy same
  have co := coefficients pos short size live clear
  have big : (1:ℝ) < 2^jump n := one_lt_pow₀ (by norm_num) (Nat.succ_ne_zero _)
  have incl := sub.trans inside
  obtain ⟨t,ht,missed⟩ := co.missed (f := f)
    (fun z hz => relation z (incl (sphere_subset_closedBall hz))) (by positivity)
    positive big (jump_bound n)
  have low : ‖f x‖ < M * (2^jump n)^(t+1) := (small x hc).trans_lt
    (lt_mul_of_one_lt_right positive (one_lt_pow₀ big (Nat.succ_ne_zero _)))
  refine (barrier pr hit (diff.mono incl) hx low missed).trans ?_
  rw [loss,pow_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ big.le (mem_range.mp ht)) positive.le

end CutOverlaps.Barrier
