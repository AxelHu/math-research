import PlaneGap.Haar

/-! Variances of averages over an additional finite set of deterministic
refinement rules. The rule may change every view and every endpoint. -/

noncomputable section

namespace PlaneGap.Law

open Finset Real

variable {A R : Type*} [Fintype A] [Fintype R] (P : Law A) (Q : Law R)

theorem variance_centered (f : A → ℝ) :
    P.variance f = P.avg (fun x => (f x - P.avg f)^2) := by
  simp only [variance, sub_sq, avg_add, avg_sub, avg_const, avg_mul_right, avg_mul]
  ring

theorem variance_mix (f : R → A → ℝ) :
    P.variance (fun x => Q.avg (fun r => f r x)) ≤ Q.avg (fun r => P.variance (f r)) := by
  simp_rw [variance_centered]
  rw [avg_swap Q P (fun r x => (f r x - P.avg (f r)) ^ 2),
    avg_swap P Q (fun x r => f r x)]
  apply avg_mono
  intro x
  rw [← avg_sub]
  exact Q.avg_sq _

theorem variance_mix_sum {m : ℕ} (f : R → ℕ → A → ℝ) (C : ℝ)
    (h : ∀ r, ∑ j ∈ range m, P.variance (f r j) ≤ C) :
    ∑ j ∈ range m, P.variance (fun x => Q.avg (fun r => f r j x)) ≤ C := by
  have h1 := Q.avg_mono h
  rw [avg_const, avg_sum] at h1
  apply le_trans _ h1
  apply sum_le_sum
  intro j _
  exact variance_mix P Q (fun r => f r j)

theorem variance_many {m n : ℕ} (f : ℕ → ℕ → A → ℝ) (C : ℝ)
    (h : ∀ r, r < n → ∑ j ∈ range m, P.variance (f r j) ≤ C) :
    ∑ r ∈ range n, ∑ j ∈ range m, P.variance (f r j) ≤ n * C := by
  apply le_trans (sum_le_sum fun r hr => h r (mem_range.mp hr))
  simp only [sum_const,card_range,nsmul_eq_mul,le_refl]

end PlaneGap.Law
