import BlockVariance

noncomputable section
namespace FlagRecovery.Barrier
open Finset

namespace Walk

variable {S I : Type*} [Fintype I] {P : Chain S I} {H M : S → ℝ} {D J : ℝ}
    (w : Walk P H M D J)

theorem exp_line (θ a x : ℝ) :
    Real.exp (θ*a) * (1 - θ*(x+a)) ≤ Real.exp (-θ*x) := by
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-θ*(x+a)))
    (Real.exp_pos (θ*a)).le
  rw [← Real.exp_add, show θ*a + -θ*(x+a) = -θ*x by ring] at h
  linarith

include w

theorem start_cap (b : ℕ) (θ : ℝ) (s : S) :
    ceiling b D J θ - P.pot (dec M θ) b s ≤
      ceiling b D J θ * θ * (M s + margin b D J) := by
  let a := margin b D J
  have h : ∑ _k ∈ range b, Real.exp (θ*a) * (1 - θ*(M s+a)) ≤
      P.pot (dec M θ) b s := by
    apply sum_le_sum
    intro k _
    have e := w.time_band
      (f := fun t => Real.exp (θ*a) * (1 - θ*(M t+a)))
      (g := dec M θ) s k (fun t _ => exp_line θ a (M t))
    simp only [P.time_smul, P.time_sub, P.time_add, P.time_const, w.centre] at e
    exact e
  simp only [sum_const, card_range, nsmul_eq_mul, a] at h
  unfold ceiling
  linarith

theorem valid_start (s : S) (hs : 0 < H s) : -(D+J) ≤ M s := by
  linarith [w.above s hs, w.J0]

theorem valid_next (s : S) (hs : 0 < H s) (i : I) : -(D+J) ≤ M (P.move s i) := by
  linarith [w.above s hs, (abs_le.mp (w.jump s i)).1]

theorem start_nonneg (b : ℕ) (s : S) (hs : -(D+J) ≤ M s) :
    0 ≤ M s + margin b D J := by
  unfold margin
  linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) b) w.J0]

theorem scaled_occupation {b : ℕ} {v θ : ℝ}
    (var : ∀ s, v ≤ P.atTime (fun t => (M t - M s)^2) b s)
    (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (n : ℕ) (s : S) (hs : 0 < H s) :
    price b J v * θ^2 * P.killed H (dec M θ) n s ≤
      ceiling b D J θ * min 1 (θ * (M s + margin b D J)) := by
  apply (w.corrected_bound var hθ hθ' n s hs).trans
  rw [mul_min_of_nonneg _ _ (show 0 ≤ ceiling b D J θ by unfold ceiling; positivity),
    mul_one, ← mul_assoc]
  exact le_min (sub_le_self _ (pot_nonneg _ _ _ _ _)) (w.start_cap _ _ _)

end Walk
end FlagRecovery.Barrier
