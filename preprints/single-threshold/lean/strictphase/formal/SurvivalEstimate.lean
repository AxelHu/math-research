import StartingHeight
import Occupation
import SurvivalPotential

noncomputable section
namespace FlagRecovery.Barrier
open Finset

namespace Walk

variable {S I : Type*} [Fintype I] {P : Chain S I} {H M : S → ℝ} {D J : ℝ}
    (w : Walk P H M D J)

include w

theorem survival_potential {b : ℕ} {v θ : ℝ}
    (var : ∀ s, v ≤ P.atTime (fun t => (M t - M s)^2) b s)
    (hv : 0 < v) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (n : ℕ) (s : S) (hs : 0 < H s) :
    (n : ℝ) * (price b J v * θ^2) * P.live H n s ≤
      ((b : ℝ) + (n : ℝ) * (price b J v * θ^2)) * θ * (M s + margin b D J) := by
  let a := margin b D J
  let r := Real.exp (θ*a)
  let V := P.pot (dec M θ) b
  let e := price b J v * θ^2
  let W := fun t => ceiling b D J θ - V t
  let K := fun t => M t + a
  have hr : 0 < r := Real.exp_pos _
  have he : 0 ≤ e := mul_nonneg (price_pos b w.J0 hv).le (sq_nonneg _)
  have mart (t : S) (_ : 0 < H t) : P.step K t = K t := by
    unfold K
    rw [P.step_add, P.step_const, w.centred]
  have drift (t : S) (_ : 0 < H t) : P.step W t + e*r ≤ W t + e*r*θ*K t := by
    have lb : e * dec M θ t ≤ P.step V t - V t := by
      unfold V
      rw [P.pot_diff]
      have hd := w.block_drift (var t) hθ hθ'
      unfold e price dec
      linarith
    have low : r * (1 - θ * K t) ≤ dec M θ t := exp_line _ _ _
    unfold W
    rw [P.step_sub, P.step_const]
    linarith [mul_le_mul_of_nonneg_left low he]
  have h := P.live_potential H W K (fun t => -(D+J) ≤ M t)
    (mul_nonneg he hr.le) hθ (fun t ht => sub_nonneg.mpr (w.upper_potential hθ b t ht))
    (w.start_nonneg b) w.valid_next mart drift n s (w.valid_start s hs)
  have upper : W s ≤ (b : ℝ) * r * θ * K s := w.start_cap _ _ _
  change (n : ℝ) * e * P.live H n s ≤ ((b : ℝ) + (n : ℝ)*e) * θ * K s
  apply le_of_mul_le_mul_left _ hr
  linarith

theorem survival {b : ℕ} {v : ℝ}
    (var : ∀ s, v ≤ P.atTime (fun t => (M t - M s)^2) b s)
    (hv : 0 < v) (n : ℕ) (hn : 0 < n) (s : S) (hs : 0 < H s) :
    P.live H n s ≤ (1 + (b : ℝ) / price b J v) *
      (M s + margin b D J) / Real.sqrt (n : ℝ) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hl : 1 ≤ Real.sqrt (n : ℝ) :=
    Real.one_le_sqrt.mpr (by exact_mod_cast Nat.one_le_of_lt hn)
  have h := w.survival_potential var hv (by positivity : 0 ≤ (Real.sqrt (n : ℝ))⁻¹)
    (inv_le_one_of_one_le₀ hl) n s hs
  have hp := price_pos b w.J0 hv
  rw [inv_pow, Real.sq_sqrt hn'.le, mul_left_comm (n:ℝ), mul_inv_cancel₀ hn'.ne',
    mul_one] at h
  have hr : 0 < Real.sqrt (n : ℝ) := by positivity
  apply le_of_mul_le_mul_left _ hp
  exact h.trans_eq (by field_simp; ring)

end Walk
end FlagRecovery.Barrier
