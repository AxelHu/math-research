import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Numerical hypotheses of the vanishing theorem for every odd plane degree. -/
namespace MarkedSecants

def margin (G e a j : ℤ) : ℤ :=
  (2*G-2+2*(G-a))*(j-1) - e*(2*e-7)*(G-a-1)

theorem margin_top {G e a : ℤ} (h : 2*G = (e-1)*(e-2)) :
    margin G e a (G-2*a) = (e-6*a+2)*(G-a-1) - 2*a*(a+1) := by
  have hm : e*(2*e-7) = 4*G-4-e := by linarith
  unfold margin
  rw [hm]
  ring

theorem margin_next {G e a : ℤ} (h : 2*G = (e-1)*(e-2)) :
    margin G e a (G-2*a-1) = (e-6*a-2)*(G-a-1) - 2*(a+1)^2 := by
  have hm : e*(2*e-7) = 4*G-4-e := by linarith
  unfold margin
  rw [hm]
  ring

theorem odd_plane {e G : ℤ} (he : 9 ≤ e) (ho : e % 2 = 1)
    (hg : 2*G = (e-1)*(e-2)) :
    let a := (e+1)/6
    let j := G - (e+1)/3
    1 ≤ a ∧ 4*a+7 ≤ G ∧ 2*a+1 ≤ e-4 ∧ 2 ≤ j ∧ j ≤ G-2*a ∧
      0 < margin G e a j := by
  let a := (e+1)/6
  have large : 4*a+7 ≤ G := by
    have h : 6*a ≤ e+1 := by omega
    nlinarith [mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr he)]
  refine ⟨by omega, large, by omega, by omega, by omega, ?_⟩
  change 0 < margin G e a (G - (e+1)/3)
  have cases : e = 6*a-1 ∨ e = 6*a+1 ∨ e = 6*a+3 := by omega
  rcases cases with h | h | h
  · have ha : 2 ≤ a := by omega
    rw [show (e+1)/3 = 2*a by omega, margin_top hg, h]
    rw [h] at hg
    nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr ha)]
  · have ha : 2 ≤ a := by omega
    rw [show (e+1)/3 = 2*a by omega, margin_top hg, h]
    rw [h] at hg
    nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr ha)]
  · have ha : 1 ≤ a := by omega
    rw [show G - (e+1)/3 = G-2*a-1 by omega, margin_next hg, h]
    rw [h] at hg
    nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr ha)]

end MarkedSecants
