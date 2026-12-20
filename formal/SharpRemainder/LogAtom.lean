import SharpRemainder.LogConvex

/-! An explicit fifth-order lower bound for each atom and for the
diffuse part of the logarithmic increment. -/

noncomputable section
namespace SharpRemainder.LogTail

def gap (b : ℝ) := -Real.log (1-b)-poly b

theorem diffuse {b : ℝ} (hb : 0 ≤ b) (hl : b < 1) :
    gap b + b^5/5 ≤ b*(1/(1-b)-slope4 b) := by
  rcases hb.eq_or_lt with rfl|hp
  · norm_num [gap,poly]
  have he : b*(1/(1-b)-slope4 b) = rate b*b + b^5 := by
    unfold slope4 rate
    field_simp [(sub_pos.mpr hl).ne']
    ring
  rw [he]
  have ht := end_bound hp hl
  unfold gap
  unfold tail at ht
  linarith [pow_nonneg hb 5]

theorem log_ratio {x b : ℝ} (hx : 0 ≤ x) (hl : b < 1) :
    Real.log (1 + x*(1/(1-b))) =
      Real.log (1-(b-x))-Real.log (1-b) := by
  have hy := sub_pos.mpr hl
  rw [← Real.log_div (by linarith : 1-(b-x) ≠ 0) hy.ne']
  congr 1
  field_simp
  ring

theorem atom {x b : ℝ} (hx : 0 ≤ x) (hu : x ≤ b) (hl : b < 1) :
    x*gap b + x*(b-x)*b^4/5 ≤
      b*(Real.log (1+x*(1/(1-b)))-poly b+poly (b-x)) := by
  have hs := sub_nonneg.mpr hu
  have hb := hx.trans hu
  have hd : b-x ≤ b := by linarith
  have hc := chord hs hd hl
  have h5 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs hd 3)
    (mul_nonneg hb (sq_nonneg (b-x)))
  rw [log_ratio hx hl]
  unfold tail at hc
  unfold gap
  linarith

end SharpRemainder.LogTail
