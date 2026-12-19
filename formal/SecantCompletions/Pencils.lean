import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The numerical conditions for completions and the pencil inequality. -/
namespace SecantCompletions

/-- Count completions marked at one of their points. -/
theorem marked_count (G a : ℕ) (h : 2*a+1 < G) :
    G.choose a < G.choose (a+1) ∧
      (G.choose (a+1) - G.choose a) * (a+1) = (G - (2*a+1)) * G.choose a := by
  have hr := Nat.add_one_mul_choose_eq G a
  rw [Nat.choose_succ_succ] at hr
  have hp := Nat.choose_pos (show a ≤ G by omega)
  have hc : G.choose a < G.choose (a+1) := by
    by_contra! he
    have hu := Nat.mul_le_mul_right (a+1) he
    have hd := Nat.mul_lt_mul_of_pos_right h hp
    nlinarith only [hu, hd, hr]
  refine ⟨hc, ?_⟩
  rw [Nat.sub_mul, Nat.sub_mul]
  have he : G.choose (a+1) * (a+1) + (2*a+1) * G.choose a =
      G * G.choose a + G.choose a * (a+1) := by
    nlinarith only [hr]
  omega

/-- Two estimates for the exceptional locus with a unique residual
section in the moving-divisor bound. The input r is h⁰(A)−1. -/
theorem special_bound (G a n r : ℤ) (hg : 7*a+5 ≤ G)
    (hn : G-a-1 ≤ n) (hc : 2*r ≤ n) :
    (2*G-2-2*n) + r ≤ n-a-2 := by
  omega

theorem plane_estimates (e G a : ℤ) (h : 1 ≤ a) (he : 6*a+3 ≤ e)
    (hg : 2*G = (e-1)*(e-2)) :
    7*a+5 ≤ G ∧ 2*a+2 ≤ e-4 ∧
    (6*a+2)*(a+1) < G-2*a-1 ∧
    (4*G-4-e)*(G-2*a-1) < (2*G-2+2*(G-a))*(2*(G-2*a-1)-(G-a)) := by
  have harea : (6*a+2)*(6*a+1) ≤ (e-1)*(e-2) :=
    mul_le_mul (by omega) (by omega) (by omega) (by omega)
  have hq : 18*a^2+7*a ≤ G-2*a-1 := by nlinarith only [hg, harea]
  have hs : a ≤ a^2 := by nlinarith
  have hpos : 0 < G-2*a-1 := by nlinarith only [hs, h, hq]
  have hd : (6*a+2)*(a+1) < G-2*a-1 := by nlinarith only [hs, h, hq]
  have hn := mul_le_mul_of_nonneg_right he hpos.le
  exact ⟨by nlinarith only [hs, h, hq], by omega, hd, by nlinarith only [hd, hn]⟩

/-- The contribution of a rank-two relation in the Petri map. -/
theorem net_bound (n h z : ℤ) (hr : z - h = 2*n-44)
    (he : 1 ≤ h) (hc : 2 ≤ h → 2*z ≤ 2*n-5) :
    min (z+h-4) (88-2*n) ≤ 35 ∧
    (h = 1 → min (z+h-4) (88-2*n) ≤ 21) := by
  simp only [min_le_iff]
  omega

theorem eleven_cutoff :
    174 * (2*41-43) - 165 * 41 = 21 ∧ 45 - (11-1)/2 = 40 ∧
    165 - 2*40 = (85 : ℕ) := by decide

end SecantCompletions
