import BarrierKernel

noncomputable section
namespace FlagRecovery.Barrier
open Finset

namespace Chain

variable {S I : Type*} [Fintype I] (P : Chain S I)

/-- The probability that the initial height and the next n heights are all positive. -/
def live (H : S → ℝ) : ℕ → S → ℝ
  | 0 => fun s => if 0 < H s then 1 else 0
  | n+1 => fun s => if 0 < H s then P.step (live H n) s else 0

theorem live_le (H : S → ℝ) (n : ℕ) (s : S) : P.live H n s ≤ 1 := by
  induction n generalizing s with
  | zero =>
    simp only [live]
    split <;> norm_num
  | succ n ih =>
    simp only [live]
    split
    · exact (P.step_mono (g := fun _ => 1) (fun _ => ih _)).trans_eq (P.step_const 1 s)
    · norm_num

/-- A finite-horizon survival bound. The state need only be valid when active
    and at the first overshoot. K is harmonic at active states. -/
theorem live_potential (H W K : S → ℝ) (valid : S → Prop) {d θ : ℝ}
    (hd : 0 ≤ d) (hθ : 0 ≤ θ)
    (showW : ∀ s, valid s → 0 ≤ W s)
    (showK : ∀ s, valid s → 0 ≤ K s)
    (after : ∀ s, 0 < H s → ∀ i, valid (P.move s i))
    (harmonic : ∀ s, 0 < H s → P.step K s = K s)
    (drift : ∀ s, 0 < H s → P.step W s + d ≤ W s + d * θ * K s)
    (n : ℕ) (s : S) (hs : valid s) :
    (n : ℝ) * d * P.live H n s ≤ W s + ((n : ℝ) * d * θ) * K s := by
  induction n generalizing s with
  | zero => simpa only [Nat.cast_zero, zero_mul, add_zero] using showW s hs
  | succ n ih =>
    by_cases hit : 0 < H s
    · have hi := P.step_mono (s := s)
        (f := fun x => (n : ℝ) * d * P.live H n x)
        (g := fun x => W x + ((n : ℝ) * d * θ) * K x)
        (fun i => ih _ (after s hit i))
      rw [P.step_smul, P.step_add, P.step_smul, harmonic s hit] at hi
      have one := mul_le_mul_of_nonneg_left (P.live_le H (n+1) s) hd
      simp only [live, if_pos hit] at one ⊢
      rw [Nat.cast_succ]
      linarith [drift s hit]
    · simp only [live, if_neg hit, mul_zero]
      have := showW s hs
      have := showK s hs
      positivity

end Chain

end FlagRecovery.Barrier
