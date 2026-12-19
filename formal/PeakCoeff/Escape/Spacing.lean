import PeakCoeff.Escape.TwoGaps

/-! Multiplying the smaller displacement change by the square of
the base still gives less than the larger change. -/

noncomputable section
namespace PeakEscape
open PeakDigits PeakWindow Real

def spacing (s r n : ℕ) :=
  2*contact s*(weight s r-weight s n)/(1-weight s r*weight s n)

variable {s r n : ℕ} (hs : 3≤s)
include hs

theorem displacement (hr : 0<r) (hn : 0<n) :
    fixed s r-mixed s r n = weight s r*spacing s r n/(1-weight s r) := by
  have hp := sub_pos.mpr (weight_lt hs hr)
  have ht := sub_pos.mpr (product_lt hs hr hn)
  unfold fixed mixed spacing
  field_simp
  ring

theorem reverse_displacement (hr : 0<r) (hn : 0<n) :
    mixed s n r-fixed s n = weight s n*spacing s r n/(1-weight s n) := by
  have he : spacing s n r = -spacing s r n := by
    unfold spacing
    rw [mul_comm (weight s n),←neg_div]
    congr 1
    ring
  rw [←neg_sub,displacement hs hn hr,he,mul_neg,neg_div,neg_neg]

theorem spacing_pos (hr : 0<r) (hn : 0<n) (h : weight s n<weight s r) :
    0<spacing s r n := by
  exact div_pos (mul_pos (mul_pos (by norm_num) (contact_pos _)) (sub_pos.mpr h))
    (sub_pos.mpr (product_lt hs hr hn))

theorem consecutive_weight (r : ℕ) : (s:ℝ)^2*weight s (r+2)=weight s r := by
  have := positive hs
  simp only [weight,pow_add,inv_pow]
  field_simp

theorem lighter (r : ℕ) : weight s (r+2)<weight s r := by
  have ha : (1:ℝ)<(s:ℝ)^2 := one_lt_pow₀ (large hs) (by decide)
  have h := mul_lt_mul_of_pos_right ha (weight_pos hs (r+2))
  rw [one_mul,consecutive_weight hs] at h
  exact h

theorem spacing_ratio (hr : 0<r) :
    0<mixed s (r+2) r-fixed s (r+2) ∧
    (s:ℝ)^2*(mixed s (r+2) r-fixed s (r+2))<fixed s r-mixed s r (r+2) := by
  have hn : 0<r+2 := by omega
  have h := lighter hs r
  have hp := spacing_pos hs hr hn h
  have hx := weight_pos hs r
  have hy := weight_pos hs (r+2)
  have ht := sub_pos.mpr (weight_lt hs hr)
  have hu := sub_pos.mpr (weight_lt hs hn)
  rw [displacement hs hr hn,reverse_displacement hs hr hn]
  constructor
  · positivity
  · rw [←mul_div_assoc,←mul_assoc,consecutive_weight hs]
    exact div_lt_div_of_pos_left (mul_pos hx hp) ht (by linarith only [h])

end PeakEscape
