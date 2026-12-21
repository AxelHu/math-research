import PinnedProfiles.Price
import PinnedProfiles.Binary

/-! An explicit polynomial-in-L cost for the moving stability and reverse thresholds. -/

noncomputable section
open Finset SpreadProjections
open scoped Classical

namespace PinnedProfiles


open Real

theorem log_half {x : ℝ} (hp : 0 < x) (h : x ≤ 1) : x/2 ≤ log (1+x) := by
  have h' := log_le_sub_one_of_pos (one_div_pos.mpr (show 0 < 1+x by positivity))
  rw [one_div, log_inv] at h'
  have ha : (1+x)⁻¹ ≤ 1 - x/2 := by
    rw [← one_div,div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h hp.le]
  linarith

theorem two_nat_bound (n : ℕ) : (n:ℝ)+1 ≤ two n := by
  rw [two_nat]
  exact_mod_cast (Nat.lt_two_pow_self (n:=n))

theorem inv_two_neg (x : ℝ) : (two (-x))⁻¹ = two x := by
  rw [two,Real.rpow_neg (by norm_num),inv_inv]
  rfl

theorem two_negative_le {x : ℝ} (hx : 0 ≤ x) : two (-x) ≤ 1 := by
  rw [two,Real.rpow_neg (by norm_num)]
  exact inv_le_one_of_one_le₀ (two_one hx)

def gridCost (Γ : Type*) [Fintype Γ] : ℕ := 2*(1 + Fintype.card Γ)

theorem many_price (Γ : Type*) [Fintype Γ] {m b : ℕ} (hm : 0 < m) (hb : m ≤ b)
    {C : ℝ} (hc : 0 ≤ C) :
    price Γ b (two (-(C*b))) (two (-(8*m))) (two (-(4*m))) ≤
      two (((gridCost Γ:ℝ)+9+C)*b) := by
  let G := (Fintype.card Γ:ℝ)
  have hg : 0 ≤ G := by unfold G; positivity
  have hp : 1 ≤ (b:ℝ) := by exact_mod_cast hm.trans_le hb
  have ht : (m:ℝ) ≤ b := by exact_mod_cast hb
  have hslot : slots Γ b ≤ G * two b := mul_le_mul_of_nonneg_left (two_nat_bound b) hg
  have hs (x : ℝ) : slots Γ b * two x ≤ G * two ((b:ℝ)+x) := by
    rw [two_add,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hslot (two_pos x).le
  have h1 : slots Γ b * two (8*m) ≤ G * two ((9+C)*b) := by
    refine (hs _).trans (mul_le_mul_of_nonneg_left (two_mono ?_) hg)
    linarith [mul_nonneg hc (Nat.cast_nonneg (α:=ℝ) b)]
  have h2 : 1 + slots Γ b * two (4*m) ≤ (1+G) * two (5*b) := by
    rw [add_mul, one_mul]
    exact add_le_add (two_one (by positivity))
      ((hs _).trans (mul_le_mul_of_nonneg_left (two_mono (by linarith)) hg))
  have hp' := two_pos (-(C*b))
  have hf := log_half hp' (two_negative_le (by positivity : 0 ≤ C*b))
  have hi : 1 / log (1+two (-(C*b))) ≤ 2 * two (C*b) := by
    have h := one_div_le_one_div_of_le (half_pos hp') hf
    rw [one_div (two _ / 2),inv_div,div_eq_mul_inv 2 _,inv_two_neg] at h
    exact h
  have h3 : 2*(1+G) ≤ two ((gridCost Γ:ℝ)*b) := by
    have hh := two_nat_bound (gridCost Γ)
    have hg' : 2*(1+G) = (gridCost Γ:ℝ) := by simp [G,gridCost]
    rw [hg']
    exact (le_trans (by linarith : (gridCost Γ:ℝ) ≤ two (gridCost Γ)) (two_mono
      (le_mul_of_one_le_right (by positivity) hp)))
  rw [price,inv_two_neg,inv_two_neg,show ((gridCost Γ:ℝ)+9+C)*b =
    (gridCost Γ:ℝ)*b + (9+C)*b by ring,two_add]
  apply max_le
  · exact h1.trans (mul_le_mul_of_nonneg_right
      ((show G ≤ 2*(1+G) by linarith).trans h3) (two_pos _).le)
  · rw [div_eq_mul_one_div]
    refine (mul_le_mul h2 hi (one_div_nonneg.mpr ((half_pos hp').le.trans hf))
      (mul_nonneg (by linarith) (two_pos _).le)).trans ?_
    calc
      _ = 2*(1+G) * two (5*b+C*b) := by rw [two_add]; ring
      _ ≤ _ := mul_le_mul h3 (two_mono (by linarith)) (two_pos _).le (two_pos _).le

end PinnedProfiles
