import CouplingDecay

noncomputable section
namespace FlagRecovery.Barrier
open Finset

open Filter Topology

namespace Chain

variable {S I : Type*} [Fintype I] {P : Chain S I}
    {d : S → S → ℝ} {e : ℕ → ℝ} (h : P.Coupling d e)

theorem radius_step {g : S → ℝ} {z a : ℝ} {s : S}
    (hg : ∀ i, |g (P.move s i) - z| ≤ a) : |P.step g s - z| ≤ a := by
  have ht : P.step g s - z = P.step (fun t => g t - z) s := by
    rw [step_sub, step_const]
  rw [ht, step]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i, P.p s i * a := by
      refine sum_le_sum fun i _ => ?_
      rw [abs_mul, abs_of_nonneg (P.nonneg s i)]
      exact mul_le_mul_of_nonneg_left (hg i) (P.nonneg s i)
    _ = a := P.step_const a s

include h

theorem Coupling.tail {f : S → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (lip : ∀ s t, |f s-f t| ≤ C*d s t) (n : ℕ) (s t : S) (k : ℕ) :
    |P.atTime f (n+k) s - P.atTime f n t| ≤ C * e n := by
  induction k generalizing s with
  | zero =>
    exact (h.oscillation hC lip n s t).trans
      (mul_le_of_le_one_right (mul_nonneg hC (h.pos n)) (h.diam s t))
  | succ k ih => exact radius_step (P := P) (s := s) fun i => ih _

theorem Coupling.decay_limit {f : S → ℝ} {C m : ℝ} {s : S}
    (hC : 0 ≤ C) (lip : ∀ x y, |f x - f y| ≤ C*d x y)
    (hm : Tendsto (fun n => P.atTime f n s) atTop (𝓝 m)) :
    P.Decays (fun x => f x - m) := by
  refine ⟨_, h.total.mul_left C, fun n t => ?_⟩
  simp only [time_sub, time_const]
  rw [abs_sub_comm]
  have hm' : Tendsto (fun k => P.atTime f (n+k) s) atTop (𝓝 m) := by
    simp only [Nat.add_comm n]
    exact hm.comp (tendsto_add_atTop_nat n)
  exact le_of_tendsto ((hm'.sub_const (P.atTime f n t)).abs)
    (Eventually.of_forall (h.tail hC lip n s t))

theorem Coupling.limit {f : S → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (lip : ∀ x y, |f x-f y| ≤ C*d x y) (s : S) :
    ∃ m, Tendsto (fun n => P.atTime f n s) atTop (𝓝 m) ∧
      P.Decays (fun x => f x - m) := by
  let u := fun n => P.atTime f n s
  have inc : Summable (fun n => u (n+1)-u n) := by
    apply Summable.of_norm_bounded (h.total.mul_left C)
    intro n
    rw [Real.norm_eq_abs]
    exact h.tail hC lip n s s 1
  have t := inc.hasSum.tendsto_sum_nat.add_const (u 0)
  simp only [sum_range_sub u, sub_add_cancel] at t
  exact ⟨_,t,h.decay_limit hC lip t⟩

end Chain
end FlagRecovery.Barrier
