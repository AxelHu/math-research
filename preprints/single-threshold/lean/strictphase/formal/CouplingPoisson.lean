import CouplingLimit
import MomentCorrections

noncomputable section
namespace FlagRecovery.Barrier
open Finset

namespace Chain

variable {S I : Type*} [Fintype I] {P : Chain S I}
    {d : S → S → ℝ} {e : ℕ → ℝ} (h : P.Coupling d e)

theorem step_compare (P : Chain S I) (common : ∀ s t i, P.p s i = P.p t i)
    (s t : S) (g : S → I → ℝ) (a : I → ℝ)
    (hg : ∀ i, |g s i - g t i| ≤ a i) :
    |P.drift g s - P.drift g t| ≤ ∑ i, P.p s i * a i := by
  have he : P.drift g t = ∑ i, P.p s i * g t i :=
    sum_congr rfl fun i _ => congrArg (· * g t i) (common t s i)
  rw [he, drift, ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun i _ => ?_
  rw [← mul_sub, abs_mul, abs_of_nonneg (P.nonneg s i)]
  exact mul_le_mul_of_nonneg_left (hg _) (P.nonneg _ _)

include h

theorem Coupling.lip_drift {g : S → I → ℝ} {C : ℝ}
    (lip : ∀ x y i, |g x i - g y i| ≤ C*d x y) (x y : S) :
    |P.drift g x - P.drift g y| ≤ C*d x y :=
  (P.step_compare h.common x y g (fun _ => C*d x y) (lip x y)).trans_eq
    (P.step_const (C*d x y) x)

theorem Coupling.poisson_lip {f : S → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (lip : ∀ x y, |f x - f y| ≤ C*d x y) (hd : P.Decays f) :
    ∃ K, 0 ≤ K ∧ ∀ x y, |P.poisson f x - P.poisson f y| ≤ K*d x y := by
  refine ⟨C * ∑' n, e n, mul_nonneg hC (tsum_nonneg h.pos), fun x y => ?_⟩
  have b (n : ℕ) : ‖P.atTime f n x - P.atTime f n y‖ ≤ C*e n*d x y := by
    rw [Real.norm_eq_abs]
    exact h.oscillation hC lip n x y
  have v := (h.total.mul_left C).mul_right (d x y)
  have vu : Summable (fun n => ‖P.atTime f n x - P.atTime f n y‖) :=
    Summable.of_norm_bounded v (fun n => by rw [norm_norm]; exact b n)
  unfold poisson
  rw [← (hd.summable x).tsum_sub (hd.summable y), ← Real.norm_eq_abs]
  refine ((norm_tsum_le_tsum_norm vu).trans (vu.tsum_le_tsum b v)).trans_eq ?_
  rw [tsum_mul_right, tsum_mul_left]

end Chain
end FlagRecovery.Barrier
