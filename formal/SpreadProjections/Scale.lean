import SpreadProjections.Angular

/-! Pass from the finite bound at J to a power of the actual radius R. -/

noncomputable section
open Finset
open scoped Classical

namespace SpreadProjections


open Real

def decay (α ε : ℝ) (b : ℕ) := α / (2 * rateCost b ε)

def exponent (α ε L c₁ c₂ : ℝ) (b : ℕ) :=
  min (min c₁ c₂) (decay α ε b / log L)

theorem exponent_pos {α ε L c₁ c₂ : ℝ} {b : ℕ}
    (ha : 0 < α) (hL : 1 < L) (h₁ : 0 < c₁) (h₂ : 0 < c₂) :
    0 < exponent α ε L c₁ c₂ b := by
  have hk := rateCost_pos b ε
  have hp := log_pos hL
  unfold exponent decay
  exact lt_min (lt_min h₁ h₂) (by positivity)

theorem floor_decay {R L s c : ℝ} {J : ℕ} (hr : 1 ≤ R) (hl : 1 < L)
    (hs : 0 < s) (hc : c ≤ s / log L) (hj : J = ⌊log R / log L⌋₊) :
    exp (-s * J) ≤ exp s * R ^ (-c) := by
  have hp := log_pos hl
  have ht : log R / log L < (J:ℝ) + 1 := by rw [hj]; exact Nat.lt_floor_add_one _
  have h1 := (div_lt_iff₀ hp).mp ht
  have h2 := mul_le_mul_of_nonneg_right hc (log_nonneg hr)
  have h3 : c * log R ≤ s * ((J:ℝ)+1) := by
    refine h2.trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ hp]
    linarith [mul_lt_mul_of_pos_left h1 hs]
  rw [rpow_def_of_pos (zero_lt_one.trans_le hr), ← exp_add, exp_le_exp]
  linarith

theorem combine_powers {R L α ε c₁ c₂ B C₁ C₂ u v Δ : ℝ} {J b : ℕ}
    (hr : 1 ≤ R) (hl : 1 < L) (hj : J = ⌊log R / log L⌋₊) (ha : 0 < α)
    (hb : 0 < B) (h₁ : 0 ≤ C₁) (h₂ : 0 ≤ C₂)
    (hu : u ≤ C₁ * R ^ (-c₁)) (hv : v ≤ C₂ * R ^ (-c₂))
    (hd : Δ ≤ max (4*B*(u+v)/α) (B * exp (-(decay α ε b) * J))) :
    Δ ≤ (4*B*(C₁+C₂)/α + B*exp (decay α ε b)) * R ^ (-exponent α ε L c₁ c₂ b) := by
  let c := exponent α ε L c₁ c₂ b
  have hc1 : c ≤ c₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hc2 : c ≤ c₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hc3 : c ≤ decay α ε b / log L := min_le_right _ _
  have h4 := hu.trans (mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_exponent_le hr (neg_le_neg hc1)) h₁)
  have h5 := hv.trans (mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_exponent_le hr (neg_le_neg hc2)) h₂)
  have hs : 0 < decay α ε b := div_pos ha (mul_pos (by norm_num) (rateCost_pos b ε))
  have h6 := floor_decay hr hl hs hc3 hj
  apply hd.trans
  rw [add_mul]
  apply max_le
  · apply le_add_of_le_of_nonneg _ (by positivity)
    rw [div_mul_eq_mul_div, mul_assoc (4*B) (C₁+C₂), add_mul]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add h4 h5)
      (by positivity)) ha.le
  · apply le_add_of_nonneg_of_le (by positivity)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h6 hb.le

end SpreadProjections
