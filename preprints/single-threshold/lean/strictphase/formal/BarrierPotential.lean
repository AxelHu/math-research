import BarrierKernel

noncomputable section
namespace FlagRecovery.Barrier
open Finset

namespace Chain

variable {S I : Type*} [Fintype I] (P : Chain S I)

/-- Summing b consecutive iterates turns a b-step drift into a one-step drift. -/
def pot (f : S → ℝ) (b : ℕ) (s : S) := ∑ k ∈ range b, P.atTime f k s

theorem pot_diff (f : S → ℝ) (b : ℕ) (s : S) :
    P.step (P.pot f b) s - P.pot f b s = P.atTime f b s - f s := by
  unfold pot
  rw [step_sum (f := fun k => P.atTime f k), ← sum_sub_distrib]
  exact sum_range_sub (fun k => P.atTime f k s) b

/-- A potential bounded above up to the first overshoot controls accumulated costs.
    Neither the start nor the killing time is restricted to a block boundary. -/
theorem killed_bound (H f V : S → ℝ) (B : ℝ) (valid : S → Prop)
    (upper : ∀ s, valid s → V s ≤ B)
    (move_valid : ∀ s, 0 < H s → ∀ i, valid (P.move s i))
    (drift : ∀ s, 0 < H s → f s ≤ P.step V s - V s)
    (n : ℕ) (s : S) (hs : valid s) :
    P.killed H f n s ≤ B - V s := by
  induction n generalizing s with
  | zero => exact sub_nonneg.mpr (upper s hs)
  | succ n ih =>
    simp only [killed]
    split
    next h =>
      have h1 := P.step_mono (f := P.killed H f n) (g := fun t => B - V t)
        (s := s) fun i => ih _ (move_valid s h i)
      rw [P.step_sub (fun _ => B), P.step_const] at h1
      linarith [drift s h]
    next => exact sub_nonneg.mpr (upper s hs)

end Chain

end FlagRecovery.Barrier
