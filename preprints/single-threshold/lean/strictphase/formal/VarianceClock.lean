import CorrectedWalk

noncomputable section
namespace FlagRecovery.Barrier
open Finset

namespace Walk

variable {S I : Type*} [Fintype I] {P : Chain S I} {H M : S → ℝ} {D J : ℝ}
    (w : Walk P H M D J)

include w

/-- Recentring the second moment costs exactly one square, since M is harmonic. -/
theorem variance_origin (x : ℝ) (s : S) :
    P.step (fun t => (M t - x)^2) s =
      P.step (fun t => (M t - M s)^2) s + (M s - x)^2 := by
  have h : (fun t => (M t - x)^2) = (fun t => (M t - M s)^2 +
      (2*(M s-x))*(M t-M s) + (M s-x)^2) := by
    funext t
    ring
  rw [h, P.step_add, P.step_add, P.step_smul, P.step_sub, P.step_const, P.step_const,
    w.centred, sub_self, mul_zero, add_zero]

/-- Exact mean quadratic variation from a bounded correction of the heat time. -/
theorem variance_clock {q : S → ℝ} {a : ℝ}
    (corr : ∀ s, P.step (fun t => (M t - M s)^2) s = a * (1 + q s - P.step q s))
    (n : ℕ) (s : S) (x : ℝ) :
    P.atTime (fun t => (M t - x)^2) n s =
      (M s - x)^2 + a * ((n:ℝ) + q s - P.atTime q n s) := by
  induction n generalizing s with
  | zero => simp [Chain.time_zero]
  | succ n ih =>
    rw [P.time_succ, funext ih, P.step_add, P.step_smul, P.step_sub, P.step_add,
      P.step_const, w.variance_origin x s, corr s, P.time_succ, Nat.cast_succ]
    ring

theorem variance_block {q : S → ℝ} {a L : ℝ}
    (corr : ∀ s, P.step (fun t => (M t - M s)^2) s = a * (1 + q s - P.step q s))
    (ha : 0 < a) (bound : ∀ s, |q s| ≤ L) :
    ∃ b : ℕ, ∀ s, a ≤ P.atTime (fun t => (M t - M s)^2) b s := by
  obtain ⟨b,hb⟩ := exists_nat_gt (1+2*L)
  refine ⟨b,fun s => ?_⟩
  have h := w.time_band (f := q) (g := fun _ => L) s b
    (fun t _ => (abs_le.mp (bound t)).2)
  rw [P.time_const] at h
  rw [w.variance_clock corr b s (M s), sub_self, zero_pow (by decide : 2 ≠ 0), zero_add]
  exact le_mul_of_one_le_right ha.le (by linarith [(abs_le.mp (bound s)).1])

end Walk
end FlagRecovery.Barrier
