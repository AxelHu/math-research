import OrbitImages.ConnectedRank

/-! Convert a two-point interpolation at k to an affine upper bound,
using the same interpolation convention as the original Lean file. -/

open OrbitImages.ConnectedRank

namespace OrbitFlags

variable {a b k d t x y : ℝ}

theorem right_of_contact (ha : a < k) (hb : k ≤ b)
    (hx : x = d + t * (a-k)) (h : interp k a b x y ≤ d) :
    y ≤ d + t * (b-k) := by
  have hab := ha.trans_le hb
  let q := (k - a) / (b - a)
  have hq : 0 < q := div_pos (sub_pos.mpr ha) (sub_pos.mpr hab)
  have hd : q * (b - a) = k-a := div_mul_cancel₀ _ (sub_pos.mpr hab).ne'
  simp only [interp, fraction, if_neg hab.ne] at h
  change (1-q)*x + q*y ≤ d at h
  rw [hx] at h
  apply (mul_le_mul_iff_right₀ hq).1
  linarith [congrArg (fun u => t*u) hd]

theorem weights (ha : a ≤ k) (hb : k ≤ b) :
    0 ≤ fraction k a b ∧ fraction k a b ≤ 1 ∧
    (1 - fraction k a b) * a + fraction k a b * b = k := by
  by_cases he : a = b
  · simp [fraction,he,show k = b by linarith]
  have hp := sub_pos.mpr (lt_of_le_of_ne (ha.trans hb) he)
  simp only [fraction, if_neg he]
  exact ⟨div_nonneg (sub_nonneg.mpr ha) hp.le, (div_le_one hp).2 (by linarith),
    by linarith [div_mul_cancel₀ (k-a) hp.ne']⟩

end OrbitFlags
