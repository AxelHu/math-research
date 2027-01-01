import PoissonSeries

noncomputable section
namespace FlagRecovery.Barrier
open Finset

namespace Chain

variable {S I : Type*} [Fintype I] (P : Chain S I)

/-- Synchronize the two initial states by using the same successive letters. -/
def synchronous : Chain (S × S) I where
  move st i := (P.move st.1 i, P.move st.2 i)
  p st := P.p st.1
  nonneg st := P.nonneg st.1
  total st := P.total st.1

/-- No triangle inequality is needed. The motivating example is a small
    positive power of projective distance between decomposable lines. -/
structure Coupling (d : S → S → ℝ) (e : ℕ → ℝ) : Prop where
  common : ∀ s t i, P.p s i = P.p t i
  d0 : ∀ s t, 0 ≤ d s t
  diam : ∀ s t, d s t ≤ 1
  pos : ∀ n, 0 ≤ e n
  total : Summable e
  contract : ∀ n s t, P.synchronous.atTime (fun u => d u.1 u.2) n (s,t) ≤ e n * d s t

variable {P} {d : S → S → ℝ} {e : ℕ → ℝ} (h : P.Coupling d e)

include h

theorem Coupling.oscillation {f : S → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (lip : ∀ s t, |f s-f t| ≤ C*d s t) (n : ℕ) (s t : S) :
    |P.atTime f n s - P.atTime f n t| ≤ C * e n * d s t := by
  have aux (k : ℕ) (x y : S) :
      |P.atTime f k x - P.atTime f k y| ≤
        C * P.synchronous.atTime (fun u => d u.1 u.2) k (x,y) := by
    induction k generalizing x y with
    | zero => exact lip x y
    | succ k ih =>
      have hstep : P.step (P.atTime f k) y = ∑ i, P.p x i * P.atTime f k (P.move y i) := by
        exact sum_congr rfl (fun i _ => congrArg (· * P.atTime f k (P.move y i)) (h.common y x i))
      rw [P.time_succ, P.synchronous.time_succ, hstep, step, step, mul_sum]
      rw [← sum_sub_distrib]
      apply (abs_sum_le_sum_abs _ _).trans
      apply sum_le_sum
      intro i _
      rw [← mul_sub, abs_mul, abs_of_nonneg (P.nonneg x i)]
      apply (mul_le_mul_of_nonneg_left (ih (P.move x i) (P.move y i)) (P.nonneg x i)).trans_eq
      exact mul_left_comm _ _ _
  refine (aux n s t).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.contract n s t) hC

end Chain
end FlagRecovery.Barrier
