import BarrierKernel
import BarrierExponential

noncomputable section
namespace FlagRecovery.Barrier
open Finset

variable {S I : Type*} [Fintype I]

/-- The corrected height M lies within D of H and has jumps of size at most J. -/
structure Walk (P : Chain S I) (H M : S → ℝ) (D J : ℝ) : Prop where
  D0 : 0 ≤ D
  J0 : 0 ≤ J
  correct : ∀ s, |M s - H s| ≤ D
  centred : ∀ s, P.step M s = M s
  jump : ∀ s i, |M (P.move s i) - M s| ≤ J

namespace Walk

variable {P : Chain S I} {H M : S → ℝ} {D J : ℝ} (w : Walk P H M D J)

include w

theorem centre (n : ℕ) : P.atTime M n = M := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [P.time_succ, ih]
    exact funext w.centred

theorem time_band {f g : S → ℝ} (s : S) (n : ℕ)
    (h : ∀ t, |M t - M s| ≤ (n : ℝ) * J → f t ≤ g t) :
    P.atTime f n s ≤ P.atTime g n s := by
  induction n generalizing s with
  | zero => exact h s (by simp)
  | succ n ih =>
    apply P.step_mono
    intro i
    refine ih _ (fun t ht => h _ ?_)
    have hi := w.jump s i
    rw [Nat.cast_succ, add_mul, one_mul]
    exact (abs_sub_le (M t) (M (P.move s i)) (M s)).trans (add_le_add ht hi)

/-- A lower bound on the conditional variance is needed only over a block.
    The appearing quantity is the second moment about the actual starting height. -/
theorem block_drift {s : S} {n : ℕ} {v θ : ℝ}
    (var : v ≤ P.atTime (fun t => (M t - M s)^2) n s)
    (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) :
    Real.exp (-θ*M s) * (1 + (4 * (1 + (n : ℝ) * J))⁻¹ * θ^2 * v) ≤
      P.atTime (fun t => Real.exp (-θ*M t)) n s := by
  let d := (4 * (1 + (n : ℝ) * J))⁻¹ * θ^2
  have hJ := w.J0
  have hd : 0 ≤ d := by unfold d; positivity
  have h := w.time_band
    (f := fun t => Real.exp (-θ*M s) * (1 + -θ * (M t-M s) + d * (M t-M s)^2))
    (g := fun t => Real.exp (-θ*M t)) s n (fun t ht =>
      gain_jump hθ hθ' (by positivity)
        (by linarith [(le_abs_self _).trans ht]))
  simp only [P.time_smul, P.time_add, P.time_sub, P.time_const, w.centre,
    sub_self, mul_zero, add_zero] at h
  exact le_trans (mul_le_mul_of_nonneg_left (add_le_add (le_refl (1 : ℝ))
    (mul_le_mul_of_nonneg_left var hd)) (Real.exp_pos _).le) h

end Walk

end FlagRecovery.Barrier
